"""Small exact checks from the plant equations. Run next to verify.py."""
from fractions import Fraction as Q
from itertools import product
from math import lcm
import json
from pathlib import Path
import verify


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def full_scan(m, steps):
    """Enumerate all allowed boxes, commands and contained state-grid points.

    Zero is a grid point. Each continuous box splits into orthants whose vertices
    belong to the state grid. The two signed decay residuals are affine on each
    orthant. Their pointwise test at every grid point and every extreme noise
    vector therefore certifies the full continuous box. For each state, store a
    bit mask of all robust commands and intersect these masks over each box.
    """
    axes = [range(-int(x / a), int(x / a) + 1) for x, a in zip(m.X, m.alpha)]
    intervals = [[(i, j) for i in axis for j in axis if i <= j and (j-i)*a <= 2*r]
                 for axis, a, r in zip(axes, m.alpha, m.r)]
    limits = [int(u / h) for u, h in zip(m.U, steps)]
    ticks = product(*(range(-c, c + 1) for c in limits))
    commands = sorted((sum(g * abs(k) * h for g, k, h in zip(m.gamma, ks, steps)),
                       tuple(k*h for k, h in zip(ks, steps))) for ks in ticks)
    disturbances = list(product(*(sorted({w, -w}) for w in m.W)))
    # Common integer scaling leaves every inequality unchanged.
    scales = [lcm(*(v.denominator for v in
                    [*(a*h for a, h in zip(row, m.alpha)), m.b[i]*steps[i],
                     m.W[i], m.rho[i]*m.alpha[i], m.eta[i]]))
              for i, row in enumerate(m.A)]
    shifts = [[tuple(int(s * (b*v+d)) for s, b, v, d in zip(scales, m.b, u, w))
               for w in disturbances] for _, u in commands]
    masks = {}
    for location in product(*axes):
        x = tuple(t*a for t, a in zip(location, m.alpha))
        ax = [int(s * sum(a*y for a, y in zip(row, x))) for s, row in zip(scales, m.A)]
        bound = [int(s * (r*abs(y)+e)) for s, r, y, e in zip(scales, m.rho, x, m.eta)]
        masks[location] = sum(
            1 << idx for idx, scenarios in enumerate(shifts)
            if all(abs(ax[i]+offset[i]) <= bound[i]
                   for offset in scenarios for i in range(len(x))))
    full = (1 << len(commands)) - 1
    worst, empty, count, answers = Q(0), 0, 0, {}
    for box in product(*intervals):
        lo, hi = tuple(zip(*box))
        active = full
        for location in product(*(range(a, b+1) for a, b in box)):
            active &= masks[location]
        best = commands[(active & -active).bit_length()-1] if active else (None, ())
        answers[lo, hi] = best
        cost, _ = best
        empty += int(cost is None)
        if cost is not None:
            worst = max(worst, cost)
        count += 1
    threshold = None if empty else worst
    cert = verify.certificate(m, steps, check=True)
    check(cert['value'] == threshold, ('threshold', m, steps))
    cost, u = answers[tuple(cert['l']), tuple(cert['h'])]
    check(cost == threshold, ('witness cost', m, steps))
    if threshold is not None:
        check(tuple(cert['action']) == u, ('witness action', m, steps))
    return dict(boxes=count, empty_boxes=empty, box_command_pairs=count*len(commands),
                states=len(masks), commands=len(commands), candidates=cert['N'],
                threshold=str(threshold) if threshold is not None else None)


def run():
    scans = []
    for a, b, eta in product(['-2/3', '-1/3', '1/6', '1/3', '2/3'],
                             ['-3/4', '-1/2', '-1/8', '1/2', '3/4'],
                             [['7/12', '5/12'], ['1/3', '1/4']]):
        m = verify.model([[a, '1/6'], ['-1/6', b]], ['3/2', '4/3'], ['1/20', '1/25'],
                         ['1/3', '1/2'], eta, [1, 1], ['7/10', '4/5'],
                         ['3/5', '7/6'], ['3/8', '5/12'], ['1/2', '1/3'], ['1/3', '1/2'])
        scans.append(dict(diagonal=[a, b], eta=eta, **full_scan(m, m.delta)))
    # A full-domain observation, two zero caps and a zero cost threshold.
    m = verify.model([['1/4', '1/8'], ['-1/4', '1/4']], [1, 1], ['1/16']*2,
                     ['1/4']*2, ['1/2']*2, [1, 1], [0, 0], [1, 2],
                     [1, 1], ['1/2', '1/3'], ['1/3', '1/2'])
    scans.append(dict(case='full_domain', **full_scan(m, m.delta)))
    # This two-dimensional family has genuine residue pruning.
    m = verify.model([['-1/2', 1], [1, '1/2']], [1, 1], ['1/16']*2, [0, 0], ['1/2']*2,
                     [1, 1], ['9/8']*2, [1, '3/2'], ['3/32', '1/8'], ['1/16', '1/8'],
                     ['1/8', '1/16'])
    scans.append(dict(case='compression', **full_scan(m, m.delta)))
    check(scans[-1]['candidates'] < 30*15, 'No pruning')
    # Tight dyadic total but non-dyadic minimizers of magnitudes 1/3, 2/3.
    pair = verify.model([['2/3', 0], [0, '5/6']], [1]*2, [0]*2, [0]*2, ['1/3', '1/6'],
                        [1]*2, [1]*2, [1]*2, [0]*2, [1]*2, [1]*2)
    scalar = lambda A, eta, U: verify.model([[A]], [1], [0], [0], [eta], [1], [U],
                                             [1], [0], [1], [1])
    tests = [
        ('tight_sum', pair, Q(1), False),
        ('slack_sum', pair, Q(5, 4), True),
        ('cap_forces_third', scalar('2/3', '1/3', '1/3'), Q(1), False),
        ('cap_forces_half', scalar('3/4', '1/4', '1/2'), Q(1, 2), True),
        ('zero_cutoff', scalar(1, 0, 1), Q(1), True),
    ]
    edges = []
    for name, m, budget, expected in tests:
        K = verify.cutoff(m, budget)[0]
        if name == 'zero_cutoff':
            check(K == 0, name)
        for extra in product(range(2), repeat=m.n):
            profile = [K + e for e in extra]
            row = full_scan(m, tuple(Q(1, 2**k) for k in profile))
            observed = row['threshold'] is not None and Q(row['threshold']) <= budget
            check(observed == expected, (name, profile))
            edges.append(dict(case=name, budget=str(budget), K=K, bits=profile,
                              admitted=observed, **row))
    summary = dict(two_state_cases=len(scans), finite=sum(r['threshold'] is not None for r in scans),
                   boxes=sum(r['boxes'] for r in scans),
                   box_command_pairs=sum(r['box_command_pairs'] for r in scans),
                   cutoff_cases=len(tests), cutoff_profiles=len(edges))
    result = dict(summary=summary, all_widths=scans, cutoff=edges)
    Path(__file__).with_name('all_boxes.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(summary, indent=2))


if __name__ == '__main__':
    run()

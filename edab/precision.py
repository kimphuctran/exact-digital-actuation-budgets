"""Dyadic existence and optimal fractional precision with exact rational data."""
from fractions import Fraction as Q
from itertools import product
from math import lcm
from .certify import Grid, cells, affine_rows, direct_rows, q, floor, precision_design


def cutoff(c, alpha, budget):
    """The least K satisfying the sufficient denominator bound in the paper."""
    p = q(budget)
    if p < 0:
        raise ValueError("budget must be nonnegative")
    g = Grid.create(c, alpha, 1)
    denominators = [u.denominator for u in c.U]
    for cell in cells(g):
        for i, pair in enumerate(affine_rows(c, g, cell)):
            for form in pair:
                denominators[i] = lcm(denominators[i], form.const.denominator,
                                      *(v.denominator for v in form.coeff))
    resource = lcm(p.denominator, *(d * w.denominator
                                    for d, w in zip(denominators, c.gamma)))
    bound = max(max(denominators), resource * sum(c.gamma))
    k = 0
    while (1 << k) < bound:
        k += 1
    return dict(K=k, D=denominators, D_P=resource)


def _dyadic(value):
    d = value.denominator
    return (d & (d-1)) == 0


def _neighbours(cell):
    """Distinct ordinary corners and unit axial neighbours inside this cell."""
    points = set()
    for corner in product(*(sorted({lo, hi}) for lo, hi, _, _ in cell)):
        points.add(corner)
        for j, (lo, hi, _, _) in enumerate(cell):
            if lo != hi:
                step = 1 if corner[j] == lo else -1
                points.add(corner[:j] + (corner[j] + step,) + corner[j+1:])
    return sorted(points)


def dyadic_existence(c, alpha, budget):
    """Test whether any finite dyadic profile works at fixed information.

    A failure records one maximal box. Row numbers are one-based here.
    The input is a Model.read instance with fixed rational normalized units.
    """
    p = q(budget)
    info = cutoff(c, alpha, p)
    grid = Grid.create(c, alpha, 1)
    checked = 0
    for cell in cells(grid):
        for left in _neighbours(cell):
            checked += 1
            right = tuple(x + d for x, d in zip(left, grid.d))
            low, high = direct_rows(c, grid, left, right)
            def reject(reason, row=None):
                return dict(info, feasible=False, checked=checked, reason=reason,
                            left=list(left), right=list(right), row=row,
                            lower=list(map(str, low)), upper=list(map(str, high)))
            for i, (a, b) in enumerate(zip(low, high), 1):
                if a > b:
                    return reject("empty real row", i)
            action = [max(a, min(Q(0), b)) for a, b in zip(low, high)]
            demand = sum(w*abs(x) for w, x in zip(c.gamma, action))
            if demand > p:
                return reject("real demand exceeds budget")
            for i, (a, b, x) in enumerate(zip(low, high, action), 1):
                if a == b and not _dyadic(x):
                    return reject("non-dyadic singleton", i)
                if demand == p and not _dyadic(x):
                    return reject("non-dyadic minimizer at tight budget", i)
    return dict(info, feasible=True, checked=checked, common_bits=info['K'])


def optimal_precision(c, alpha, budget, *, weights=None, ceilings=None,
                      max_vertices=2_000_000, max_profiles=100_000):
    """Unrestricted search or exact componentwise capped search.

    Use a feasible incumbent from the same search space. For finite ceilings
    the existing solver visits that box directly in cost order. Limits return
    inconclusive unless a certificate has already settled the question.
    """
    costs = (Q(1),)*c.n if weights is None else tuple(q(w) for w in weights)
    if len(costs) != c.n or any(w <= 0 for w in costs):
        raise ValueError("provide a positive rational cost for each channel")
    p = q(budget)
    g = Grid.create(c, alpha, 1)
    if p < 0:
        raise ValueError("budget must be nonnegative")
    if ceilings is not None:
        return precision_design(c, g.alpha, p, (0,)*c.n, tuple(ceilings),
                                weights=costs, max_vertices=max_vertices,
                                max_profiles=max_profiles)
    diagnosis = dyadic_existence(c, g.alpha, p)
    if not diagnosis["feasible"]:
        return dict(status="infeasible", existence=diagnosis)
    B = diagnosis["K"] * sum(costs)
    upper = tuple(floor(B/w) for w in costs)
    result = precision_design(c, g.alpha, p, (0,)*c.n, upper, weights=costs,
                              max_vertices=max_vertices, max_profiles=max_profiles)
    if result["status"] == "infeasible":
        raise ArithmeticError("cutoff and search disagree")
    return dict(result, existence=diagnosis)

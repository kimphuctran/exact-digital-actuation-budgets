"""Regression for design with externally supplied engineering ceilings."""
from fractions import Fraction as Q
from itertools import product
import verify


def run():
    m = verify.model([['8/7', 0], [0, '8/7']], [1, 1], [0, 0], [0, 0],
                     [1, 1], [1, 1], [2, 2], [1, 1], ['1/2', '1/2'], [1, 1], [1, 1])
    budget = Q(3, 7)
    K, den, cost_den = verify.cutoff(m, budget)
    if (K, list(den), cost_den) != (4, [7, 7], 7):
        raise AssertionError('Incorrect common cutoff')

    def resource(k):
        delta = tuple(Q(1, 2**ki) for ki in k)
        threshold = verify.certificate(m, delta, check=True)['value']
        if threshold != verify.brute(m, delta, True):
            raise AssertionError(('Inconsistent resource', k))
        return threshold

    if (resource((4, 4)), resource((2, 4)), resource((2, 5))) != (Q(3, 8), Q(7, 16), Q(13, 32)):
        raise AssertionError('Unexpected thresholds')
    costs, ceilings = (1, 5), (2, 5)
    candidates = []
    for k in product(*(range(1 + cap) for cap in ceilings)):
        value = resource(k)
        if value is not None and value <= budget:
            candidates.append((sum(c*j for c, j in zip(costs, k)), k))
    if candidates != [(27, (2, 5))] or K * sum(costs) != 24:
        raise AssertionError(('Unexpected constrained optimum', candidates))
    print('18 ceiling-constrained profiles checked. Unique feasible profile (2, 5), cost 27.')


if __name__ == '__main__':
    run()

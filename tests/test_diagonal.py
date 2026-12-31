"""Regression tests for unrestricted rational state-transition diagonals."""
from fractions import Fraction as Q
from itertools import product
import random
import unittest

from edab.certify import (
    Grid, Model, affine_rows, cells, certify, continuous_budget, direct_box,
    direct_rows, exhaustive, precision_design, verify_certificate,
)


def state_points(g, left, right):
    """Vertices after splitting each physical interval at zero."""
    axes = []
    for a, l, h in zip(g.alpha, left, right):
        axis = {a*l, a*h}
        if l < 0 < h:
            axis.add(Q(0))
        axes.append(sorted(axis))
    return list(product(*axes))


def uncapped_extrema(c, states):
    """Intersect the two signed constraints at every physical test point."""
    lower, upper = [], []
    for i, row in enumerate(c.A):
        bounds = []
        for x in states:
            allowance = c.rho[i]*abs(x[i]) + c.eta[i]
            drift = sum(a*v for a, v in zip(row, x))
            for w in {-c.W[i], c.W[i]}:
                bounds.append(((-allowance-drift-w)/c.b[i],
                               (allowance-drift-w)/c.b[i]))
        lower.append(max(lo for lo, _ in bounds))
        upper.append(min(hi for _, hi in bounds))
    return tuple(lower), tuple(upper)


def command_minimum(c, g, states):
    """Evaluate the original inequalities directly for every command."""
    best = None
    for ticks in product(*(range(-m, m+1) for m in g.cap)):
        u = tuple(k*d for k, d in zip(ticks, g.delta))
        valid = all(
            abs(sum(a*v for a, v in zip(c.A[i], x)) + c.b[i]*u[i] + w)
            <= c.rho[i]*abs(x[i]) + c.eta[i]
            for x in states for i in range(c.n) for w in {-c.W[i], c.W[i]}
        )
        if valid:
            cost = sum(w*abs(v) for w, v in zip(c.gamma, u))
            best = cost if best is None else min(best, cost)
    return best


class ArbitraryDiagonalTests(unittest.TestCase):
    def test_selectors_boundaries_and_caps(self):
        for a, rho in [(Q(i, 4), Q(1, 2)) for i in range(-4, 5)] + [(0, 0)]:
            for d in (0, 1, 3, 5, 8):
                c = Model.read(dict(A=[[a]], b=[1], X=[1], W=[0], rho=[rho],
                                    eta=["1/4"], rbar=[Q(d, 8)], gamma=[1], U=[1]))
                g = Grid.create(c, "1/4", "1/3")
                for l in range(-4, 5):
                    for h in range(l, min(4, l+d)+1):
                        pts = state_points(g, (l,), (h,))
                        v = command_minimum(c, g, pts)
                        self.assertEqual(direct_box(c, g, (l,), (h,))[0], v,
                                         (a, rho, d, l, h))
                self.check_compiler(c, g)
                self.check_budget(c, g)

    def test_coupled_high_resolution_replay(self):
        c = Model.read(dict(A=[["-3/4", "1/4"], ["1/4", "1/8"]], b=[1, 1],
                            X=[1, 1], W=[0, 0], rho=["1/2"]*2, eta=["1/4"]*2,
                            rbar=["1/16"]*2, gamma=[1, "3/2"], U=[1, 1]))
        step = Q(1, 65536)
        cert = certify(c, step, step)
        self.assertEqual(cert["required_budget"], "1/4")
        self.assertEqual(cert["candidate_vertices"], 960)
        self.assertEqual(cert["maximal_boxes"], 15099740161)
        self.assertTrue(verify_certificate(c, step, step, cert))
        self.assertEqual(continuous_budget(c, step)["required_budget"], "1/4")

    def test_ceiling_constrained_optimum(self):
        c = Model.read(dict(A=[["8/7", 0], [0, "8/7"]], b=[1]*2, X=[1]*2,
                            W=[0]*2, rho=[0]*2, eta=[1]*2, rbar=[0]*2,
                            gamma=[1]*2, U=[2]*2))
        # The unrestricted common profile (4,4) violates the first ceiling.
        # Its cost of 24 cannot be used to prune the constrained search.
        solution = precision_design(c, 1, "3/7", [0, 0], [2, 5], weights=[1, 5])
        self.assertEqual(solution["status"], "optimal")
        self.assertEqual(solution["bits"], [2, 5])
        self.assertEqual(solution["cost"], "27")
        self.assertEqual(solution["certificate"]["required_budget"], "13/32")
        self.assertEqual(certify(c, 1, ["1/4", "1/16"])["required_budget"], "7/16")

    def check_compiler(self, c, g):
        """Check all affine values, even after a first infeasibility."""
        for cell in cells(g):
            rows = affine_rows(c, g, cell)
            for left in product(*(range(p, q+1) for p, q, _, _ in cell)):
                right = tuple(l+d for l, d in zip(left, g.d))
                lo, hi = uncapped_extrema(c, state_points(g, left, right))
                for i, pair in enumerate(rows):
                    for f, target in zip(pair, (lo[i], hi[i])):
                        value = f.const + sum(a*l for a, l in zip(f.coeff, left))
                        self.assertEqual(value*g.delta[i], target, (c, g, cell, left))
                capped = (tuple(max(-u, x) for u, x in zip(c.U, lo)),
                          tuple(min(u, y) for u, y in zip(c.U, hi)))
                self.assertEqual(direct_rows(c, g, left), capped)

    def check_budget(self, c, g):
        cert = certify(c, g.alpha, g.delta)
        exact = exhaustive(c, g.alpha, g.delta, all_widths=True)
        self.assertIn(exact["status"], ("finite", "infeasible"))
        for key in ("status", "required_budget"):
            self.assertEqual(cert[key], exact[key])
        self.assertTrue(verify_certificate(c, g.alpha, g.delta, cert))
        return cert["status"]

    def test_seeded_coupled_contracts(self):
        rng = random.Random(90113)
        seen = set()
        for case in range(90):
            n = 1 + case % 3
            def draw(values):
                return [rng.choice(values) for _ in range(n)]
            A = [draw([Q(j, 4) for j in range(-3, 4)]) for _ in range(n)]
            rho = draw([Q(0), Q(1, 4), Q(1, 2)])
            c = Model.read(dict(
                A=A, b=draw([1, 2, "3/2"]), X=[1]*n, W=draw([0, "1/8"]),
                rho=rho, eta=[(1-r)*rng.choice([Q(1, 2), 1]) for r in rho],
                rbar=draw([0, "1/4", "1/2", "3/4", 1]),
                gamma=draw(["1/2", 1, "4/3"]), U=draw([0, "3/4", 1, 2]),
            ))
            g = Grid.create(c, draw([1, "1/2"]), draw([1, "1/2", "1/3", "1/4"]))
            self.check_compiler(c, g)
            seen.add(self.check_budget(c, g))
        self.assertEqual(seen, {"finite", "infeasible"})

    def test_remaining_model_assumptions(self):
        raw = dict(A=[[-1]], b=[1], X=[1], W=[0], rho=["1/2"], eta=[0],
                   rbar=[0], gamma=[1], U=[1])
        self.assertEqual(Model.read(raw).A[0][0], -1)
        for key, value in (("b", 0), ("gamma", 0), ("W", -1), ("rho", 1),
                           ("eta", "3/4"), ("rbar", 2), ("U", -1)):
            with self.assertRaises(ValueError):
                Model.read({**raw, key: [value]})


if __name__ == "__main__":
    unittest.main()

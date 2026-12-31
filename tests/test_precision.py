import unittest
from pathlib import Path
from fractions import Fraction as Q
from edab import Model, load, certify, dyadic_existence, optimal_precision

ROOT = Path(__file__).resolve().parents[1]
def fixture(name):
    return Model.read(load(ROOT / 'examples' / (name + '.json')))

class PrecisionTests(unittest.TestCase):
    def test_interior_singleton(self):
        c = fixture("axial_obstruction")
        d = dyadic_existence(c, 1, 1)
        self.assertFalse(d['feasible'])
        self.assertEqual(d['left'], [-3])
        self.assertEqual(d['lower'], ['1/6'])
        self.assertEqual(d['lower'], d['upper'])

    def test_excluded_incumbent(self):
        c = Model.read(dict(A=[['8/7',0],[0,'8/7']], b=[1]*2, X=[1]*2,
                            W=[0]*2, rho=[0]*2, eta=[1]*2, rbar=['1/2']*2,
                            gamma=[1]*2, U=[2]*2))
        self.assertEqual(dyadic_existence(c, 1, '3/7')['K'], 4)
        self.assertEqual(certify(c, 1, ['1/4','1/16'])['required_budget'], '7/16')
        result = optimal_precision(c, 1, '3/7', weights=(1,5), ceilings=(2,5))
        self.assertEqual((result['status'],result['bits'],result['cost']),
                         ('optimal',[2,5],'27'))
        self.assertEqual(result['certificate']['required_budget'], '13/32')
        self.assertEqual(optimal_precision(c, 1, '3/7', ceilings=(2,4))['status'],
                         'infeasible')

    def test_unrestricted(self):
        c = fixture('positive_margin')
        result = optimal_precision(c, '1/16', '5/4')
        self.assertEqual(result['existence']['K'], 10)
        self.assertEqual((result['bits'],result['cost']), ([4,5],'9'))
        self.assertEqual(result['certificate']['required_budget'],'39/32')
        self.assertEqual(optimal_precision(c,'1/16','5/4',max_profiles=1)['status'],
                         'inconclusive')

    def test_binding_budget(self):
        c = Model.read(dict(A=[['2/3']], b=[1], X=[1], W=[0], rho=[0],
                            eta=['1/3'], rbar=[0], gamma=[1], U=[1]))
        self.assertFalse(dyadic_existence(c, 1, '1/3')['feasible'])
        self.assertTrue(dyadic_existence(c, 1, '1/2')['feasible'])
        self.assertEqual(optimal_precision(c,1,'1/3')['status'],'infeasible')
        self.assertEqual(optimal_precision(c,1,'1/2')['bits'],[1])

if __name__ == '__main__':
    unittest.main()

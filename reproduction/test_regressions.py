"""Small exact regression tests in addition to the seeded verification."""
from verify import *
B,M,T,G,J,S=fixtures()
# ordinary sign-cell corners miss a genuine interior empty lattice interval
E=model([['1/5']],[1],[0],[0],['1/5'],[5],[2],[1],[0],[1],[1])
for x in [-5,-1,0,5]:
    assert demand(E,direct_rows(E,(x,),(x,)),E.delta)[0] is not None
assert demand(E,direct_rows(E,(-2,),(-2,)),E.delta)[0] is None
assert certificate(E,E.delta,True)['value'] is None
# The fixed information cutoff detects tight-budget and singleton obstructions.
assert cutoff(J,Q(1,3))[0]==2
assert not admits(J,Q(1,3),2)
assert admits(J,Q(1,2),1)
assert not admits(S,Q(1),cutoff(S,Q(1))[0])
# Row bounds at switching equalities and for weak/negative self-dynamics.
for A in [Q(-1,2),Q(1,2),Q(-1,4),Q(0),Q(1,4),Q(-1)]:
    F=model([[A]],[1],[0],['1/2'],['1/2'],[1],[2],[1],['1/2'],['1/2'],['1/4'])
    assert certificate(F,F.delta,True)['value']==brute(F,F.delta,True)
    for l,h in boxes(F,True):
        assert demand(F,direct_rows(F,l,h),F.delta)[0]==command_oracle(F,l,h,F.delta)
# Known 16-bit certificate in a case with a nonmonotone own-state row.
F=replace(G,alpha=dyadic(16,2),delta=dyadic(16,2))
r=certificate(F,F.delta,True);assert r['N']==960 and r['value']==Q(1,4)
# Monotonicity at fixed information (extended-real order).
for F in [B,M,G,J,S]:
    last=None
    for k in range(7):
        v=certificate(F,dyadic(k,F.n),True)['value']
        if last is not None:assert v is not None and v<=last
        last=v
# The first row contains a command, although half-step erosion empties it.
lo,hi=direct_rows(M,(0,0),(3,1))[0]
assert (lo,hi)==(Q(-2,25),Q(-1,50))
assert lo<=-Q(1,16)<=hi and lo+Q(1,32)>hi-Q(1,32)
print('All named regression checks passed.')

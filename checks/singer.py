"""Finite tests for Extending finite Sidon prefixes beyond the separation bound.

Run with Python 3, assertions enabled. Every candidate host is checked by
differences. Sections 4 and 5 are tested in the integers independently of
the curve and character estimates used in the limiting argument.
"""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement
from math import e, factorial
from fractions import Fraction


if not __debug__:
    raise RuntimeError("Run without -O")


def host(q):
    L=q*q+q+1
    for c in range(1,q):
        # T^3 = T+c. Test the powers modulo the scalar factors first.
        def mul(x,y):
            a,b,d=x
            e,f,g=y
            return ((a*e+c*(b*g+d*f))%q,(a*f+b*e+b*g+d*f+c*d*g)%q,(a*g+b*f+d*e+d*g)%q)
        z,h,m=(1,0,0),(0,1,0),L
        while m:
            if m&1:
                z=mul(z,h)
            h=mul(h,h)
            m//=2
        if not (z[0] and z[1:]==(0,0)):
            continue
        a,b,d=0,0,1
        D=set()
        for i in range(L):
            if a==0:
                D.add((i+1)%L)
            a,b,d=b,d,(b+c*a)%q
        if len(D)!=q+1:
            continue
        if len({(x-y)%L for x in D for y in D if x!=y})==L-1:
            assert {1,2,4}<=D and 8 not in D
            return D,c
    raise AssertionError(q)

def is_sidon(D):
    return len({abs(x-y) for x,y in combinations(D,2)})==len(D)*(len(D)-1)//2


def gaps(A):
    return {abs(x-y) for x,y in combinations(A,2)}


def finish(A,B,D):
    """Repair repeated differences, then test the exact prefix and all sums."""
    C=B-D
    remove={max(x,y) for x,y in combinations(C,2) if abs(x-y) in gaps(A)}
    assert len(remove)<=len(gaps(A))
    S=A|(C-remove)
    assert min(B)>2*max(A) and {x for x in S if x<=max(A)}==A
    assert is_sidon(S)
    sums={x+y for x,y in combinations_with_replacement(S,2)}
    assert len(sums)==len(S)*(len(S)+1)//2
    return S


def integer_conflicts(B,U):
    return {(x,y,x+y-a,a) for x,y in combinations_with_replacement(sorted(B),2)
            for a in U if x+y-a in B}


def simultaneous(D,L):
    A={1,2,4,8,13}
    assert is_sidon(A)
    U=A-D
    R={x:x+(L if 5*x<2*L else 0) for x in D}
    B=set(R.values())
    marks=set()
    for a in U:
        for x in D:
            choices=[y for y in D if (x+y-a)%L in D]
            assert len(choices)==1
            X,Y=R[x],R[choices[0]]
            if X<=Y and 5*(X+Y-a)<7*L:
                marks.add(X)
    assert marks=={x for x,_,_,_ in integer_conflicts(B,U)}
    anchors={R[x] for x in A&D}
    S=finish(A,B,marks|anchors)
    assert 5*max(S)<7*L
    return len(S)


def forest(D,L,A):
    a=max(A)
    B={x or L for x in D if (x or L)>2*a}
    assert is_sidon(A) and A-D=={a}
    C=integer_conflicts(B,{a})
    assert C==integer_conflicts(B,A)
    source={z:(x,y) for x,y,z,_ in C}
    assert len(source)==len(C)
    parent={s:z for z,pair in source.items() for s in pair}
    assert len(parent)==sum(len(set(pair)) for pair in source.values())
    depth={}
    for z in sorted(source,reverse=True):
        depth[z]=1+depth[parent[z]] if z in parent else 0
    children={z:set(pair)&source.keys() for z,pair in source.items()}
    paired={}
    for z,ch in children.items():
        if depth[z]%2==0 and ch:
            paired[z]=min(ch)
    people=set(paired)|set(paired.values())
    assert len(people)==2*len(paired)
    remove=set(paired.values())|{min(source[z]) for z in source.keys()-people}
    assert len(remove)<=len(C)-len(paired)
    assert all(remove & {x,y,z} for x,y,z,_ in C)
    S=finish(A,B,remove)
    assert max(S)<=L

    # Independently enumerate the ordered paths via modular partners.
    partner={x:y for x in D for y in D if (x+y-a)%L in D}
    assert set(partner)==D and all(partner[partner[x]]==x for x in D)
    paths=defaultdict(int)
    reverse=defaultdict(list)
    for x in D:
        y=partner[x]
        X,Y=x or L,y or L
        if min(X,Y)<=2*a or X+Y-a>L:
            continue
        z=X+Y-a
        reverse[z].append(X)
        w=z
        j=0
        while True:
            paths[z,j]+=1
            t=partner[w%L] or L
            if t<=2*a or w+t-a>L:
                break
            w+=t-a
            j+=1
        assert j==depth[z]
    assert set(reverse)==set(source)
    ties=defaultdict(int)
    for z,xx in reverse.items():
        w=partner[z%L] or L
        if z!=w and z+w-a<=L and w in reverse:
            for j in range(1,depth[z]+1):
                ties[z+w-a,j]+=len(xx)*len(reverse[w])
    upto=max(depth.values(),default=0)+2
    AA=[sum(h>=j for h in depth.values()) for j in range(upto)]
    BB=[0]+[sum(len(ch)==2 and depth[z]+1>=j for z,ch in children.items())
            for j in range(1,upto)]
    for j in range(upto):
        assert len({z for z,h in paths if h==j})==AA[j]
        assert all(paths[z,j]==len(set(source[z])) for z in depth if depth[z]>=j)
        assert len({z for z,h in ties if h==j})==BB[j]
    for (z,j),n in ties.items():
        x,y=source[z]
        assert n==2*len(set(source[x]))*len(set(source[y]))
    assert len(paired)==sum(AA[j]-AA[j+1]-BB[j]+BB[j+1]
                           for j in range(1,upto-1,2))
    if C:
        # Without repair, a conflict with the external mark really occurs.
        assert not is_sidon(A|B)
    return len(C),len(paired),BB[1],max(depth.values(),default=0),len(S)


def constant_check():
    a=lambda j: Fraction(1,2*factorial(j+2))
    partial=Fraction(3,4)+sum(a(j)-a(j+1)-(a(j+1)-a(j+2))/4
                              for j in range(1,16,2))
    assert partial>Fraction(8117420159,10**10)
    assert abs(float(partial)-(25/24-5/(8*e)))<1e-14


if __name__=="__main__":
    constant_check()
    print("q c conflicts pairs ties depth size4 size5")
    rows=[]
    for q in (29,53,79,103,127,193,251,331,433,503,601,809,1009):
        L=q*q+q+1
        D,c=host(q)
        row=forest(D,L,{1,2,4,8})
        rows.append(row)
        print(q,c,*row,simultaneous(D,L))
    assert all(sum(r[i] for r in rows)>0 for i in range(3))
    assert max(r[3] for r in rows)>=3
    print("All finite tests passed.")

# Independent (non-GAP) model of the 20.66 counterexample on 8 points = F_2^3 (points are 0..7, xor = vector addition).
import itertools, sys
from itertools import product
INF=7  # projective label for infinity
lab={0:0,1:1,2:2,3:4,4:3,5:7,6:5,INF:6}       # projective point -> vector code (preprint's labelling, e1=1,e2=2,e3=4)
inv_lab={v:k for k,v in lab.items()}
def mob(a,b,c,d):
    def f(z):
        if z==INF:
            return INF if c%7==0 else (a*pow(c,-1,7))%7
        den=(c*z+d)%7
        if den==0: return INF
        return ((a*z+b)*pow(den,-1,7))%7
    return f
def toperm(f): return tuple(lab[f(inv_lab[x])] for x in range(8))
def mul(p,q): return tuple(p[q[x]] for x in range(8))   # (p*q)(x)=p(q(x))
def inv(p):
    r=[0]*8
    for i,x in enumerate(p): r[x]=i
    return tuple(r)
ID=tuple(range(8))
def order(p):
    k=1;q=p
    while q!=ID: q=mul(q,p);k+=1
    return k
def closure(gens):
    S={ID};fr=[ID]
    while fr:
        nf=[]
        for x in fr:
            for g in gens:
                y=mul(g,x)
                if y not in S: S.add(y);nf.append(y)
        fr=nf
    return S
def affine(p): return all(p[x^y^z]==p[x]^p[y]^p[z] for x in range(8) for y in range(8) for z in range(8))
PSL=set()
for a,b,c,d in product(range(7),repeat=4):
    if (a*d-b*c)%7==1: PSL.add(toperm(mob(a,b,c,d)))
print("|PSL(2,7)| as perms:",len(PSL),"all affine:",all(affine(p) for p in PSL))
AGL=[p for p in itertools.permutations(range(8)) if affine(p)]
print("|AGL(3,2)|:",len(AGL))
A=[tuple(x^a for x in range(8)) for a in range(8)]
B=[p for p in AGL if p[0]==0]
C=sorted(PSL)
print("|A|,|B|,|C|:",len(A),len(B),len(C))
def prodset(X,Y): return {mul(x,y) for x in X for y in Y}
print("AB,AC,BC sizes:",len(prodset(A,B)),len(prodset(A,C)),len(prodset(B,C)))
# harmonic conjugate on projective line: d with cross-ratio (a,b;c,d) = -1 ; via Mobius map sending (0,INF,1)->(a,b,c), d = image of 6 (= -1)
def harm_proj(a,b,c):
    if len({a,b,c})<3: return a
    for p in PGL:
        if p[0]==a and p[INF]==b and p[1]==c: return p[6]
PGLmaps=[]
for a,b,c,d in product(range(7),repeat=4):
    if (a*d-b*c)%7!=0:
        f=mob(a,b,c,d); PGLmaps.append({z:f(z) for z in list(range(7))+[INF]})
PGL=PGLmaps
H=[[[0]*8 for _ in range(8)] for _ in range(8)]
for a in range(8):
    for b in range(8):
        for c in range(8):
            H[a][b][c]=lab[harm_proj(inv_lab[a],inv_lab[b],inv_lab[c])]
def harmonic(p): return all(p[H[a][b][c]]==H[p[a]][p[b]][p[c]] for a in range(8) for b in range(8) for c in range(8))
T_in_AGL=[p for p in AGL if harmonic(p)]
print("|AGL ∩ Harm|:",len(T_in_AGL),"equals C:",set(T_in_AGL)==PSL)
T_all=[p for p in itertools.permutations(range(8)) if harmonic(p)]
print("|Harm| in S8:",len(T_all))
print("translations in Harm:",[a for a in range(8) if harmonic(A[a])])
if __name__=="__main__":
    import json
    json.dump({"H":H},open("harm.json","w"))
    # closure of 3 base points under harm
    for base in [(0,1,2),(0,1,6)]:
        known=list(base);chain=[]
        ch=True
        while ch and len(known)<8:
            ch=False
            for a,b,c in itertools.permutations(known,3):
                d=H[a][b][c]
                if d not in known: known.append(d);chain.append((a,b,c,d));ch=True;break
        print("base",base,"chain",chain,"closed size",len(known))

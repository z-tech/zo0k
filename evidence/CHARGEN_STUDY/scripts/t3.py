import itertools, random
from ff import *
from t1 import *
from t2 import *
random.seed(3)

def fold_gen(F,theta,cols):   # col_i + theta (col_{i+m} - col_i)
    m=len(cols)//2
    return [F.A(cols[i],F.M(theta,F.S(cols[i+m],cols[i]))) for i in range(m)]
def fold_c2(F,theta,cols):   # existing char-2 form col_i + theta (col_i + col_{i+m})
    m=len(cols)//2
    return [F.A(cols[i],F.M(theta,F.A(cols[i],cols[i+m]))) for i in range(m)]
def mle(F,v,x):  # x list top bit first
    cur=v[:]
    for t in x: cur=fold_gen(F,t,cur)
    return cur[0]

def stage_sim(F,mu,verbose=False):
    n=2**mu
    v=[F.rnd() for _ in range(n)]; k=[F.rnd() for _ in range(n)]
    vec=[F.rnd() for _ in range(2*mu)]; coins=coins_from_vector(F,mu,vec)   # mask coins (may be 'malicious': arbitrary)
    c=F.rnd()  # hidden constant
    ip=0
    for i in range(n): ip=F.A(ip,F.M(v[i],k[i]))
    claim=F.A(ip,c)    # unmasked stage-start claim <v,k> + c
    # check stage-start identity: sum_b [<v_b,k_b> + M(b) + c prod b] == claim
    tot=0
    for bits in itertools.product([0,1],repeat=mu):
        idx=sum(bt<<(mu-1-i) for i,bt in enumerate(bits))
        tot=F.A(tot,F.A(F.M(v[idx],k[idx]),F.A(M_at(F,coins,mu,list(bits)),F.M(c,1 if all(bits) else 0))))
    assert tot==claim,"stage start identity"
    run=claim; theta=[]
    vv,kk=v[:],k[:]
    for j in range(1,mu+1):
        m=len(vv)//2
        # honest h_j poly: data part
        h=[0]
        for i in range(m):
            lv=[vv[i],F.S(vv[i+m],vv[i])]; lk=[kk[i],F.S(kk[i+m],kk[i])]
            h=padd(F,h,pmul(F,lv,lk))
        th_so_far=theta[:]
        hM=partial_sum_poly(F,coins,mu,th_so_far+[0]*(mu-len(th_so_far)),j)  # theta_<j only used
        pr=1
        for t in th_so_far: pr=F.M(pr,t)
        hidden=[0,F.M(c,pr)]
        H=ptrim(padd(F,padd(F,h,hM),hidden)); H=H+[0]*(3-len(H))
        # verifier: gets c0,c2, reconstructs c1
        c0,c2=H[0],H[2]
        c1=F.S(F.S(F.S(run,F.M(two(F,1),c0)),c2),0)
        assert c1==H[1],("c1 recon",F.p,F.k,mu,j)
        assert F.A(H[0],F.A(F.A(H[0],H[1]),H[2]))==run
        th=F.rnd(); theta.append(th)
        run=F.A(F.A(H[0],F.M(H[1],th)),F.M(H[2],F.M(th,th)))
        vv=fold_gen(F,th,vv); kk=fold_gen(F,th,kk)
    # final
    prodth=1
    for t in theta: prodth=F.M(prodth,t)
    final=F.A(F.M(vv[0],kk[0]),F.A(dot(F,coeff_vector(F,mu,theta),vec),F.M(c,prodth)))
    assert final==run,("final",F.p,F.k,mu)
    return True

def run_all():
    cnt=0
    for F in allfields():
        for mu in range(1,6):
            for _ in range(6):
                stage_sim(F,mu); cnt+=1
    print("stage sumchecks passed:",cnt)
    # char 2: generalized fold == existing fold
    for F in [GF(2,1),GF(2,3),GF(2,4)]:
        for _ in range(50):
            th=F.rnd(); cols=[F.rnd() for _ in range(8)]
            assert fold_gen(F,th,cols)==fold_c2(F,th,cols)
    print("char2: fold_gen == existing foldOnce")
    # in odd char the existing fold is NOT the multilinear binding
    F=GF(5,1); th=3; cols=[1,2,3,4]
    print("odd char existing fold != lerp:", fold_gen(F,th,cols)!=fold_c2(F,th,cols))
run_all()

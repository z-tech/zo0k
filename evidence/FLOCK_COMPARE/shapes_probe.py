import importlib.util, os, sys
sys.dont_write_bytecode=True
here=os.path.dirname(os.path.abspath(__file__))
def load(n,p):
    s=importlib.util.spec_from_file_location(n,os.path.join(here,p)); m=importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
P=load('profile25','profile25.py'); g=P.g
Q=P.Q; clog2=P.clog2
def sm_profile_x(p,q,mu0,mu_later,Tmax,lam,rate0_inv,colfactor):
    lm=clog2(p+q); N1=q+3*lm+1; m=2**mu0
    def level(msg,mu_s,nsize=None,rinv=4):
        kap=1
        while True:
            K=msg+kap; n=2**clog2(rinv*(K if nsize is None else nsize))
            if n<=K: return None
            d=g.reludr_delta(n,K); t=g.min_t(d,lam)
            if t is None: return None
            if t<=kap: return dict(m=2**mu_s,mu=mu_s,a=msg,kappa=kap,K=K,n=n,delta=d,t=t)
            kap=t
    L0msg=-(-N1//m); B0=2**(L0msg.bit_length()-1); C0=-(-max(0,N1-m*B0)//m)
    st0=level(B0+C0,mu0,B0,rate0_inv)
    if st0 is None or st0["kappa"]>B0: return None
    st0.update(B=B0,C=C0); stages=[st0]
    while stages[-1]["K"]>Tmax:
        prev=stages[-1]; chosen=None
        for mu_s in range(mu_later,0,-1):
            m_s=2**mu_s
            if prev["B"]%m_s: continue
            B=prev["B"]//m_s; C=-(-(prev["K"]-prev["B"])//m_s)
            L=level(B+C,mu_s)
            if L is None or L["kappa"]>B: continue
            L.update(B=B,C=C); chosen=L; break
        if chosen is None: return None
        stages.append(chosen)
        if len(stages)>12: return None
    return g._sm_finish(lm,stages,lam,4,colfactor)
def both(p,q,mu0,mu_later,Tmax,rate0_inv,bits=100):
    for lam in range(bits+1,bits+30):
        Pc=sm_profile_x(p,q,mu0,mu_later,Tmax,lam,rate0_inv,True)
        if Pc is not None and Pc["total"]<=Q(1,2**bits):
            return sm_profile_x(p,q,mu0,mu_later,Tmax,lam,rate0_inv,False),Pc,lam
    return None,None,None
if __name__=="__main__":
    q=2**25-64
    for mu0 in (4,5,6):
      for r in (2,4):
        for ml in (3,4,5):
          for T in (512,):
            Pf,Pc,lam=both(64,q,mu0,ml,T,r)
            print(mu0,r,ml,T, None if Pf is None else (lam,Pf['S'],Pf['reads'],Pf['oracle'],[(s['m'],s['n'],s['K'],s['t']) for s in Pf['stages']]))

"""Floating-point checks of the ingredients of the paper. Not part of any proof."""
import numpy as np
rng=np.random.default_rng(1)
# sphere quadrature
def sph(n=48,m=96):
    z,w=np.polynomial.legendre.leggauss(n); p=2*np.pi*(np.arange(m)+.5)/m
    Z,P=np.meshgrid(z,p,indexing='ij'); S=np.sqrt(1-Z**2)
    return np.stack([S*np.cos(P),S*np.sin(P),Z],-1).reshape(-1,3),(np.outer(w,np.ones(m))*2*np.pi/m).ravel()
O,W=sph()
def rot():
    q,r=np.linalg.qr(rng.normal(size=(3,3))); return q*np.sign(np.diag(r))
def m_(g): return 1+g*O[:,2]**2
def Phi(G,g): return W@(m_(g)*np.einsum('ij,jk,ik->i',O,G,O)**-.5)
def gradPhi(G,g):
    h=np.einsum('ij,jk,ik->i',O,G,O); return -.5*np.einsum('i,ij,ik->jk',W*m_(g)*h**-1.5,O,O)
def PG(G,g): return -np.sqrt(np.linalg.det(G))/(2*np.pi)*gradPhi(G,g)
def tau(G,g): return np.sqrt(np.linalg.det(G))/(8*np.pi)*Phi(G,g)
def Theta(x,G,g,N=(300,600)):
    o,w=sph(*N); h2=np.einsum('ij,jk,ik->i',o,G,o)
    return np.sqrt(np.linalg.det(G))/(8*np.pi)*(w@((1+g*o[:,2]**2)*h2**-.5*np.maximum((o@x)**2/h2-1,0)))
def direct(x,G,g,n=40):
    """T chi_E(x), polar coordinates about x (kernel times r^2 integrated along rays)."""
    o,w=sph(200,400); Gi=np.linalg.inv(G)
    a=np.einsum('ij,jk,ik->i',o,Gi,o); b=o@(Gi@x); c=x@Gi@x-1
    D=b*b-a*c; ok=D>0; r1=np.where(ok,(-b-np.sqrt(np.maximum(D,0)))/a,0); r2=np.where(ok,(-b+np.sqrt(np.maximum(D,0)))/a,0)
    r1=np.maximum(r1,0); r2=np.maximum(r2,0)
    return w@((1+g/2*(1-o[:,2]**2))*(r2**2-r1**2)/2)/(4*np.pi)
e1=e2=0
for k in range(6):
    R=rot(); ax=np.exp(rng.uniform(-.5,.5,3)); G=R@np.diag(ax**2)@R.T; g=rng.uniform(1,3)
    P=PG(G,g); t=tau(G,g)
    u=rng.normal(size=3); u/=np.linalg.norm(u); L=np.linalg.cholesky(G)
    xi=L@u*rng.uniform(.1,.9); xo=L@u*rng.uniform(1.2,2.5)
    e1=max(e1,abs(direct(xi,G,g)-(t-.5*xi@P@xi)))
    e2=max(e2,abs(direct(xo,G,g)-(t-.5*xo@P@xo)-Theta(xo,G,g)))
print('interior quadratic (closed form) vs direct integration, max error',e1)
print('exterior formula for Theta_E vs direct integration, max error',e2)
# matched ellipsoid: Newton for grad Phi(G)=-Q, then recover a known one
def solve(Q,g,G0):
    B=[];
    for i in range(3):
        for j in range(i,3):
            H=np.zeros((3,3)); H[i,j]=H[j,i]=1; B.append(H)
    G=G0.copy()
    for it in range(60):
        F=gradPhi(G,g)+Q; h=np.einsum('ij,jk,ik->i',O,G,O)
        rhs=np.array([np.sum(F*H) for H in B])
        J=np.array([[.75*(W@(m_(g)*np.einsum('ij,jk,ik->i',O,A,O)*np.einsum('ij,jk,ik->i',O,C,O)*h**-2.5)) for C in B] for A in B])
        d=np.linalg.solve(J,-rhs); D=sum(a*H for a,H in zip(d,B)); s=1.
        while np.linalg.eigvalsh(G+s*D)[0]<=0.2*np.linalg.eigvalsh(G)[0]: s/=2
        G=G+s*D
        if np.abs(D).max()<1e-13: break
    return G
worst=0
for k in range(6):
    R=rot(); ax=np.exp(rng.uniform(-.5,.5,3)); G=R@np.diag(ax**2)@R.T; g=rng.uniform(1,3)
    Gt=solve(PG(G,g),g,np.eye(3)); lam=(np.linalg.det(G)/np.linalg.det(Gt))**(1/3)
    worst=max(worst,np.abs(lam*Gt-G).max(),abs(2*np.pi/np.sqrt(np.linalg.det(Gt))-1))
print('matched ellipsoid of an ellipsoid is itself with theta=1, max error',worst)
# lower bounds (cv1), (cv2) after the substitution omega=g^{-1/2} zeta/|.|, aspect ratios up to e^2
mn=mc=9e9; O2,W2=sph(120,240)
for k in range(300):
    R=rot(); G=R@np.diag(np.exp(rng.uniform(-2,2,3)))@R.T; w,V=np.linalg.eigh(G); rt=V@np.diag(w**.5)@V.T
    Y=rng.normal(size=(3,3)); Y=Y+Y.T
    if k%3==0: Y=np.outer(V[:,k%3],V[:,k%3])
    if k%3==1: Y=np.outer(V[:,2],V[:,2])
    g=rng.uniform(0,3); X=rt@Y@rt; mm=1+g*O2[:,2]**2; h=np.einsum('ij,jk,ik->i',O2,G,O2); D=np.sqrt(w.prod())
    mn=min(mn,(W2@(mm*np.einsum('ij,jk,ik->i',O2,X,O2)**2*h**-2.5))/((8*np.pi/15)*w[0]/D*np.sum(Y*Y)))
    P=D/(4*np.pi)*np.einsum('i,ij,ik->jk',W2*mm*h**-1.5,O2,O2)
    mc=min(mc,np.linalg.eigvalsh(rt@P@rt)[0]/(w[0]/3))
print('ratios for (cv1) and (cv2) (must be >=1), min',mn,mc)
# focal set lemma: Gm within (1+-e)GE, e<=s^2/(8a^2): focal support + 3s^2/(8a) <= support of E
mn=9e9
for k in range(20000):
    s=np.sort(np.exp(rng.uniform(-1.5,1.5,3))); R=rot(); GE=R@np.diag(s**2)@R.T; e=s[0]**2/(8*s[2]**2)
    X=rng.normal(size=(3,3)); X=X+X.T; X/=np.abs(np.linalg.eigvalsh(X)).max(); A=R@np.diag(s)@R.T
    Gm=GE+e*A@X@A; v=rng.normal(size=3); v/=np.linalg.norm(v)
    if k%2: v=np.linalg.eigh(Gm)[1][:,k//2%3]
    hf=np.sqrt(max(v@Gm@v-np.linalg.eigvalsh(Gm)[0],0)); mn=min(mn,(np.sqrt(v@GE@v)-hf)*s[2]/s[0]**2)
print('focal depth * a/s^2 (must be >=3/8), min',mn)
# gap estimate: pointwise lower bounds
mn1=mn2=9e9
for k in range(400):
    R=rot(); ax=np.exp(rng.uniform(-1,1,3)); G=R@np.diag(ax**2)@R.T; A=R@np.diag(ax)@R.T
    Q0=rot()*1.; q=np.concatenate([Q0,-Q0]); al=np.full(6,1/6); p=q@A
    u=rng.normal(size=(400,3)); u/=np.linalg.norm(u,axis=1)[:,None]; u*=rng.uniform(0,1,(400,1))**(1/3); y=u@A
    z=p[None]-y[:,None]; r=np.linalg.norm(z,axis=2); b=1-u@q.T; t=z[...,2]**2/r**2; l=2*ax.max(); s=ax.min(); gg=G[0,0]+G[1,1]
    for d in (1e-3,1e-2,.1,.5):
        F=(al*b/r**3*(1-t-d)).sum(1); lo=gg/(36*l**5)-d/s*(al/r**2*((1-t)<2*d)).sum(1); mn1=min(mn1,(F-lo).min())
        F=(al*b/r**3*(t-d)).sum(1); lo=G[2,2]/(36*l**5)-d/s*(al/r**2*(t<2*d)).sum(1); mn2=min(mn2,(F-lo).min())
print('gap pointwise bounds, min slack (must be >=0)',mn1,mn2)

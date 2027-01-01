import sys,json,itertools,math
from functools import lru_cache

def shape(N,e):
    b=1<<e
    K=(N+b**3-1)//b**3
    h=3
    while math.comb(h,3)<K:h+=1
    T=[(i,j,k) for k in range(h) for j in range(k) for i in range(j)][:K]
    T[-1],T[0]=T[0],T[-1]
    assert {j for triple in T[:-1] for j in triple}==set(range(h))
    return h,b,K,T

def gate(t,a,b,M):
    return (((~a&~b) if t&1 else 0)|((~a&b) if t&2 else 0)|
            ((a&~b) if t&4 else 0)|((a&b) if t&8 else 0))&M

def columns(K):
    return [sum(((i>>j)&1)<<i for i in range(K)) for j in range((K-1).bit_length())]

def truth(inputs,G,M):
    V=list(inputs)
    for t,a,b in G:V.append(gate(t,V[a],V[b],M))
    return V

def rank_target(T,h):
    return [sum((j in tri)<<r for r,tri in enumerate(T)) for j in range(h)]

def verify_rank(T,h,G,O):
    K=len(T)
    V=truth(columns(K),G,(1<<K)-1)
    assert [V[o] for o in O]==rank_target(T,h)
    live=set(O)
    d=(K-1).bit_length()
    for i in reversed(range(len(G))):
        assert i+d in live
        live.update(G[i][1:])
    return len(G)

def mod(a,p):
    while a.bit_length()>=p.bit_length():a^=p<<(a.bit_length()-p.bit_length())
    return a

@lru_cache(None)
def field(e):
    for p in range((1<<e)+1,2<<e,2):
        if all(mod(p,d) for d in range(3,1<<(1+e//2),2)):return p
    raise AssertionError

def letter_masks(h,e):
    # F(0), nucleus, F(infinity), F(1), F(X), ...
    assert h<=e+3
    p=field(e)
    yield from ([1<<(j*e+i) for i in range(e)] for j in range(3))
    for s in range(h-3):
        rows=[1<<i for i in range(e)]
        for k in (1,2):
            for t in range(e):
                word=mod(1<<(s*k+t),p)
                for i in range(e):
                    if word>>i&1:rows[i]|=1<<(k*e+t)
        yield rows

def letters(h,e):
    seen={}
    G=[];out=[]
    for rows in letter_masks(h,e):
        W=[]
        for row in rows:
            a=row&-row
            u=a.bit_length()-1
            key=a
            while row!=key:
                v=row^key
                low=v&-v
                key|=low
                if key not in seen:
                    seen[key]=3*e+len(G)
                    G.append((6,u,low.bit_length()-1))
                u=seen[key]
            W.append(u)
        out.append(W)
    return G,out

def dec(e):
    if e==1:return 0
    return (1<<e)+dec(e//2)+dec(e-e//2)

def overhead(e):
    a=e//2
    return dec(a)+dec(e-a)+(1<<a)

def pairs(tri):
    a,b,c=tri
    def color(u):return (u//2)%2 if u<4 else u%2
    if color(a)==color(b):return a,b,c
    if color(a)==color(c):return a,c,b
    return b,c,a

def npairs(N,T,b):
    P={pairs(t)[:2] for t in T[:-1]}
    assert (0,1) in P
    return len(P)*b*b

def rank_scan(T,h,G,O):
    K=len(T);M=(1<<K)-1
    d=(K-1).bit_length()
    verify_rank(T,h,G,O)
    V=truth(columns(K),G,M)
    fan=[[] for _ in V]
    for i,(_,a,b) in enumerate(G,d):
        assert 0<=a<i and 0<=b<i
        fan[a].append(i);fan[b].append(i)
    for i in range(d,len(V)):
        reach={i};q=[i]
        for u in q:
            for v in fan[u]:
                if v not in reach:reach.add(v);q.append(v)
        W=V.copy();W[i]^=M
        for u in sorted(q[1:]):
            t,a,b=G[u-d];W[u]=gate(t,W[a],W[b],M)
        obs=0
        for o in O:obs|=V[o]^W[o]
        assert 0<(obs&V[i])<obs
        for j,x in enumerate(V):
            if j not in reach:
                assert 0<((x^V[i])&obs)<obs
    return len(G)

def point(k,e,R):
    N=10**k
    h,b,K,T=shape(N,e);m=h*b
    assert e>=2 and K>=4
    U=verify_rank(T,h,*R)
    A=len(letters(h,e)[0])
    P=npairs(N,T,b)
    GA=4*(N+P)-2
    GQ=U+A+h*overhead(e)+2*m-1
    GR=3*m-1
    blocks=(N+32767)//32768
    side=list(map(str,(N,blocks,blocks,N,GA,0,m-1,m)))
    name='conic-'+str(k)+'-'+str(e)
    p=dict(id=name,n0=str(N),s1=side,s2=side,gq=str(GQ),gr=str(GR),kc='p',kp='p')
    scores=dict(W=blocks*32768+GA,S=N,C=2*m-1,L=GQ+GR,P=N)
    return p,{key:str(val) for key,val in scores.items()}

class Net:
    def __init__(self,n):
        self.n=n
        self.g=[]
    def put(self,t,a,b):
        self.g.append((t,a,b));return self.n+len(self.g)-1
    def copy(self,ins,G,O):
        wires=list(ins)
        for t,a,b in G:wires.append(self.put(t,wires[a],wires[b]))
        return [wires[o] for o in O]
    def parity(self,W,neg=False):
        assert len(W)>=2 or not neg
        z=W[0]
        for j,u in enumerate(W[1:]):z=self.put(9 if j==0 and neg else 6,z,u)
        return z
    def run(self,X,O,M):
        assert len(X)==self.n
        V=truth(X,self.g,M)
        return [V[o] for o in O]

def both(C,a,b):
    u,s=a;v,t=b
    return C.put(1<<(s*2+t),u,v),1

def decode(C,W):
    if len(W)==1:return [(W[0],0),(W[0],1)]
    i=len(W)//2
    lo=decode(C,W[:i]);hi=decode(C,W[i:])
    return [both(C,u,v) for v in hi for u in lo]

def group(C,W,f):
    i=len(W)//2
    lo=[both(C,u,(f,1)) for u in decode(C,W[:i])]
    hi=decode(C,W[i:])
    return [both(C,u,v)[0] for v in hi for u in lo]

def query(N,e,R):
    h,b,K,T=shape(N,e);m=h*b
    w=(N-1).bit_length()
    C=Net(w+m-1)
    F=C.copy(range(3*e,w),*R)
    G,O=letters(h,e)
    A=C.copy(range(3*e),G,list(itertools.chain(*O)))
    E=[]
    for j in range(h):E.extend(group(C,A[j*e:(j+1)*e],F[j]))
    Q=[C.put(6,w+j-1,E[j]) for j in range(1,m)]
    assert len(C.g)==len(R[0])+len(G)+h*overhead(e)+2*m-1
    return C,E,Q

def support(i,e,T):
    b=1<<e;p=field(e)
    x,y,z=((i>>(e*k))%(1<<e) for k in range(3))
    def val(j):
        if j<3:return (x,y,z)[j]
        s=j-3
        return mod(x^(y<<s)^(z<<(2*s)),p)
    return tuple(j*b+val(j) for j in T[i//b**3])

def answer(N,e,side):
    h,b,K,T=shape(N,e);m=h*b
    # First N inputs are literal live data wires obtained from consecutive block reads.
    C=Net(N+m-1)
    Q=list(range(N,N+m-1))
    Y=[C.parity(Q,side==1)]+Q
    sums=[[] for _ in Y];D={}
    for i in range(N):
        u,v,w=support(i,e,T)
        a,c,d=pairs((u//b,v//b,w//b))
        loc={j//b:j for j in (u,v,w)}
        pair=(loc[a],loc[c]);l=loc[d]
        if pair not in D:D[pair]=(C.put(8,Y[pair[0]],Y[pair[1]]),[])
        prod,L=D[pair]
        sums[l].append(C.put(8,i,prod))
        L.append(C.put(8,i,Y[l]))
    assert len(D)==npairs(N,T,b)
    for (u,v),(_,L) in D.items():
        d=C.parity(L)
        sums[u].append(C.put(8,d,Y[v]))
        sums[v].append(C.put(8,d,Y[u]))
    O=[C.parity(L) for L in sums]
    assert len(C.g)==4*(N+len(D))-2
    return C,O

def recon(m):
    C=Net(3*m)
    out=C.parity([C.put(8,j,C.put(6,m+j,2*m+j)) for j in range(m)])
    assert len(C.g)==3*m-1
    return C,[out]

def allbits(w):
    M=(1<<(1<<w))-1
    return M,[M//((1<<(1<<j))+1)<<(1<<j) for j in range(w)]

def tiny():
    # Rank words 00,01,10,11 omit groups 0,2,1,3 respectively.
    return 201,2,([(14,0,1),(13,0,1),(11,0,1),(7,0,1)],[2,3,4,5])

def small_case_test():
    N,e,R=tiny()
    h,b,K,T=shape(N,e);m=h*b
    rank_scan(T,h,*R)
    C,E,Q=query(N,e,R)
    A,U=answer(N,e,0);B,V=answer(N,e,1)
    H,J=recon(m)
    M,Z=allbits(m-1)
    # One column per mask, batch all valid indices.
    w=(N-1).bit_length()
    for i in range(N):
        x=[M if i>>j&1 else 0 for j in range(w)]
        y=C.run(x+Z,E+Q,M)
        S=support(i,e,T)
        expected=[M if j in S else 0 for j in range(m)]
        assert y[:m]==expected and y[m:]==[u^v for u,v in zip(Z,expected[1:])]
        D=[M if (j*j+j*19+3)%13<6 else 0 for j in range(N)]
        a=A.run(D+Z,U,M)
        b2=B.run(D+y[m:],V,M)
        assert H.run(y[:m]+a+b2,J,M)==[D[i]]
    # All basis records x all masks, each server separately.
    for C0,W,side in [(A,U,0),(B,V,1)]:
        P=M if side else 0
        for z in Z:P^=z
        q=[P]+Z
        for i in range(N):
            D=[0]*N;D[i]=M
            a=C0.run(D+Z,W,M)
            want=[0]*m
            u,v,w=support(i,e,T)
            want[u],want[v],want[w]=q[v]&q[w],q[u]&q[w],q[u]&q[v]
            assert a==want
    # Exhaust the reconstruction circuit on the attainable differences
    # by testing each possible target against each basis record.
    for i in range(N):
        E0=[M if j in support(i,e,T) else 0 for j in range(m)]
        r=[x^y for x,y in zip(q,E0)]
        for j in range(N):
            u,v,w=support(j,e,T)
            a=[0]*m;c=[0]*m
            a[u],a[v],a[w]=q[v]&q[w],q[u]&q[w],q[u]&q[v]
            c[u],c[v],c[w]=r[v]&r[w],r[u]&r[w],r[u]&r[v]
            assert H.run(E0+a+c,J,M)==[M if i==j else 0]
    # Recursive decoders and polynomial reduction for nontrivial field points.
    for width in (4,5,8):
        D=Net(width+1);O=group(D,list(range(width)),width)
        M0,X=allbits(width+1)
        assert D.run(X,O,M0)==[1<<((1<<width)+i) for i in range(1<<width)]
        assert len(D.g)==overhead(width)+(1<<width)
    h,e=6,3
    G,O=letters(h,e)
    X=columns(1<<(3*e))
    Y=truth(X,G,(1<<(1<<(3*e)))-1)
    for i in range(1<<(3*e)):
        for j in range(h):
            val=sum(((Y[u]>>i)&1)<<k for k,u in enumerate(O[j]))
            assert val==support(i,e,[(j,j,j)])[0]%(1<<e)
    count=0
    for k,(exp,R) in RANKS.items():
        real_h,_,_,triples=shape(10**k,exp)
        count+=rank_scan(triples,real_h,*R)
        point(k,exp,R)
    return dict(passed=True,indices=N,masks=1<<(m-1),basis_records=N,rank_gates=count)

def native_points():
    out=[]
    for k,(e,R) in RANKS.items():
        p,s=point(k,e,R)
        side=dict(zip('S R B U GA GP Cq Ca'.split(),map(int,p['s1'])))
        out.append(dict(n0=10**k,params=dict(k=k,e=e),servers=[side,side.copy()],
                        GQ=int(p['gq']),GR=int(p['gr']),kc='perfect',kp='perfect'))
    return out

def nominations():return []

def main():
    arg=json.load(sys.stdin)
    assert arg['k'] in RANKS
    if arg['mode']=='small_case_test':
        print(json.dumps(small_case_test()))
    else:
        assert arg['mode']=='size'
        pts=native_points()
        print(json.dumps([dict(point=p,scores=point(k,e,R)[1])
                          for p,(k,(e,R)) in zip(pts,RANKS.items())]))

RANKS={
21:[21,[[[1,1,2],[8,0,7],[1,3,4],[1,5,6],[8,9,10],[8,8,11],[4,1,2],[2,0,13],[8,14,11],[14,12,15],[2,1,2],[2,0,17],[8,18,11],[8,0,17],[8,20,11],[14,19,21],[14,16,22],[8,1,2],[8,0,24],[8,25,11],[4,3,4],[8,27,10],[8,14,28],[14,26,29],[8,0,13],[8,31,28],[8,20,28],[14,32,33],[14,30,34],[14,23,35],[2,0,7],[2,3,4],[8,38,10],[8,37,39],[8,18,39],[14,40,41],[8,20,39],[8,25,39],[14,43,44],[14,42,45],[8,3,4],[8,47,10],[8,14,48],[2,0,24],[8,50,48],[14,49,51],[4,5,6],[8,9,53],[8,31,54],[8,18,54],[8,50,54],[14,56,57],[14,55,58],[14,52,59],[14,46,60],[14,36,61],[8,27,53],[8,8,63],[8,20,63],[14,64,65],[8,38,53],[8,14,67],[8,47,53],[8,37,69],[14,68,70],[14,66,71],[8,8,69],[8,31,69],[14,73,74],[8,50,69],[2,5,6],[8,9,77],[8,14,78],[8,25,78],[14,79,80],[14,76,81],[14,75,82],[14,72,83],[8,27,77],[8,20,85],[8,38,77],[8,18,87],[14,86,88],[8,20,87],[8,25,87],[14,90,91],[14,89,92],[8,47,77],[8,14,94],[8,50,94],[14,95,96],[8,5,6],[8,9,98],[8,31,99],[8,27,98],[8,8,101],[8,18,101],[14,102,103],[14,100,104],[14,97,105],[14,93,106],[14,84,107],[14,62,108],[8,31,11],[14,12,110],[8,50,11],[14,19,112],[14,111,113],[8,37,28],[14,115,29],[8,18,28],[8,50,28],[14,117,118],[14,116,119],[14,114,120],[8,8,39],[14,122,41],[8,50,39],[8,37,48],[14,124,125],[14,123,126],[8,31,48],[8,25,48],[14,128,129],[8,20,54],[8,25,54],[14,131,132],[14,55,133],[14,130,134],[14,127,135],[14,121,136],[8,14,63],[8,50,63],[14,138,139],[8,31,67],[14,141,70],[14,140,142],[8,14,69],[8,18,69],[14,144,145],[8,25,69],[8,31,78],[8,37,85],[14,148,149],[14,147,150],[14,146,151],[14,143,152],[8,50,85],[14,154,88],[8,50,87],[8,37,94],[14,156,157],[14,155,158],[8,31,94],[8,25,94],[14,160,161],[8,18,99],[8,14,101],[14,164,103],[14,163,165],[14,162,166],[14,159,167],[14,153,168],[14,137,169],[14,15,110],[14,21,112],[14,171,172],[8,8,28],[14,174,32],[8,25,28],[14,117,176],[14,175,177],[14,173,178],[8,14,39],[14,180,43],[8,8,48],[14,124,182],[14,181,183],[8,18,48],[8,37,54],[14,185,186],[8,37,63],[14,131,188],[14,56,189],[14,187,190],[14,184,191],[14,179,192],[8,31,63],[8,25,63],[14,194,195],[8,18,67],[14,197,73],[14,196,198],[8,20,69],[14,144,200],[8,37,78],[8,18,78],[8,8,85],[14,203,204],[14,202,205],[14,201,206],[14,199,207],[8,25,85],[14,209,90],[8,8,94],[14,156,211],[14,210,212],[8,18,94],[8,37,99],[14,214,215],[8,20,99],[8,31,101],[14,218,103],[14,217,219],[14,216,220],[14,213,221],[14,208,222],[14,193,223],[8,37,11],[14,225,12],[14,226,171],[14,26,115],[14,174,33],[14,228,229],[14,227,230],[14,118,176],[8,31,39],[14,233,44],[14,232,234],[14,125,182],[8,20,48],[8,8,54],[14,238,57],[14,237,239],[14,236,240],[14,235,241],[14,231,242],[14,132,188],[8,18,63],[8,37,67],[14,245,246],[14,244,247],[8,20,67],[14,249,74],[8,8,78],[14,200,251],[14,145,252],[14,250,253],[14,248,254],[8,20,78],[8,14,85],[14,256,257],[8,37,87],[14,259,91],[14,258,260],[14,157,211],[8,20,94],[8,8,99],[8,50,99],[14,264,265],[14,263,266],[14,262,267],[14,261,268],[14,255,269],[14,243,270],[14,112,26],[14,22,272],[14,115,174],[14,40,122],[14,274,275],[14,273,276],[14,180,233],[14,49,128],[14,278,279],[14,185,237],[8,14,54],[14,64,138],[14,282,283],[14,281,284],[14,280,285],[14,277,286],[14,194,245],[8,8,67],[8,50,67],[14,289,290],[14,288,291],[14,76,147],[14,202,251],[14,293,294],[14,292,295],[8,50,78],[8,31,85],[14,297,298],[8,8,87],[14,300,95],[14,299,301],[14,160,214],[8,14,99],[8,25,99],[14,304,305],[14,263,306],[14,303,307],[14,302,308],[14,296,309],[14,287,310],[14,29,32],[14,117,33],[14,312,313],[14,232,275],[14,314,315],[14,51,129],[14,278,317],[14,186,238],[14,282,65],[14,319,320],[14,318,321],[14,316,322],[14,139,195],[14,246,289],[14,324,325],[8,25,67],[14,326,327],[14,79,148],[14,203,256],[14,329,330],[14,328,331],[8,18,85],[14,297,333],[8,14,87],[14,335,96],[14,334,336],[14,215,264],[14,161,338],[8,37,101],[14,304,340],[14,339,341],[14,337,342],[14,332,343],[14,323,344],[14,41,43],[14,124,44],[14,346,347],[14,348,48],[14,68,141],[14,282,350],[14,319,351],[14,349,352],[14,197,249],[14,290,327],[14,354,355],[14,80,149],[14,204,257],[14,357,358],[14,356,359],[14,298,333],[8,31,87],[14,362,100],[14,361,363],[14,163,217],[14,305,340],[14,265,366],[14,365,367],[14,364,368],[14,360,369],[14,353,370],[14,225,55],[14,372,190],[14,57,132],[14,374,63],[14,373,375],[14,154,209],[14,86,377],[14,67,378],[14,259,300],[14,335,362],[14,380,381],[14,164,218],[14,102,383],[14,382,384],[14,379,385],[14,376,386],[14,69,78],[14,85,382],[14,388,389],[14,88,90],[14,225,391],[14,156,91],[14,392,393],[14,394,94],[14,340,102],[14,396,383],[14,99,397],[14,395,398]],[109,170,224,271,311,345,371,387,390,399]]]}

if __name__=="__main__":main()

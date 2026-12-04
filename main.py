import json,os,urllib.request as U;F=2**64-1;NA=0xFEFEFEFEFEFEFEFE;NH=0x7F7F7F7F7F7F7F7F
MT=10**5;CAP=6000;ADV=[0,3,6,10,16,24,36,0];CB=[0,1,2,3,3,2,1,0];VM=[ADV[s//8]+CB[s%8] for s in range(64)]
def TK_(v):return [[sum(v[c*8+i] for i in range(8) if x>>i&1) for x in range(256)] for c in range(8)]
TM=TK_(VM);TW=TK_([VM[s^56] for s in range(64)]);RUNB=[sum(1<<(r2*8+f2) for r2 in range(s//8+1,8) for f2 in range(8) if abs(f2-s%8)<=r2-s//8 and (r2+f2)%2==0) for s in range(64)];DR=[(7,NA),(9,NH),(-7,NH),(-9,NA)];X=0x3F3F3F3F3F3F3F3F;Y=X<<2&F;RM={7:X,9:Y,-7:Y,-9:X};TT={};nodes=0
def sh(b,s,m):return ((b&m)<<s)&F if s>0 else (b&m)>>-s
def J(sq,king,occ,opp,side,path,cap,out):
 f=0
 for s,m in DR if king else (DR[:2] if not side else DR[2:]):
  if not (1<<sq)&m:continue
  mid=sq+s;land=sq+2*s
  if not 0<=land<64 or not (1<<mid)&m:continue
  if (opp>>mid)&1 and not (occ>>land)&1:
   f=1;nc=cap|(1<<mid)
   if not king and land//8==7-7*side:out.append((path+[land],nc,True))
   else:J(land,king,(occ&~(1<<mid)&~(1<<sq))|(1<<land),opp&~(1<<mid),side,path+[land],nc,out)
 if not f and cap:out.append((path,cap,False))
def G(bm,bk,wm,wk,side):
 men,kings,opp=(bm,bk,wm|wk) if not side else (wm,wk,bm|bk);occ=bm|bk|wm|wk;emp=~occ&F;out=[];cand=0;q=[]
 for s,m in DR:
  pc=kings|men if (s>0)==(not side) else kings
  if s>0:
   mid=((pc&m)<<s)&opp;land=((mid&m)<<s)&emp;cand|=((land&RM[s])>>2*s);t=((pc&m)<<s)&emp
  else:
   mid=((pc&m)>>-s)&opp;land=((mid&m)>>-s)&emp;cand|=((land&RM[s])<<-2*s);t=((pc&m)>>-s)&emp
  while t:
   b=t&-t;sq=b.bit_length()-1;t^=b;q.append(([sq-s,sq],0,(men>>(sq-s))&1 and sq//8==7-7*side))
 while cand:
  b=cand&-cand;sq=b.bit_length()-1;cand^=b;J(sq,(kings>>sq)&1,occ,opp,side,[sq],0,out)
 return out if out else q
def A(bm,bk,wm,wk,side,mv):
 p,cap,cr=mv;a=1<<p[0];z=1<<p[-1];B=[bm,bk,wm,wk];o=side*2
 if B[o+1]&a:B[o+1]=B[o+1]&~a|z
 elif cr:B[o]&=~a;B[o+1]|=z
 else:B[o]=B[o]&~a|z
 B[2-o]&=~cap;B[3-o]&=~cap
 return tuple(B)
def PS(T,b):return sum(T[c][b>>8*c&255] for c in range(8))
def EV(bm,bk,wm,wk,side):
 mt=100*(bm.bit_count()-wm.bit_count())+300*(bk.bit_count()-wk.bit_count());s=mt*13//12+PS(TM,bm)-PS(TW,wm)
 bom=int.from_bytes((bm|bk).to_bytes(8,'little'),'big')
 for t,sg,opp,off in ((bm,1,wm|wk,0),(wm,-1,bom,56)):
  while t:
   b=t&-t;sq=b.bit_length()-1;t^=b
   if not opp&RUNB[sq^off]:
    r=sq//8 if sg>0 else 7-sq//8;s+=sg*r*r*2
 return s if not side else -s
def AB(bm,bk,wm,wk,side,d,a,b):
 global nodes;nodes+=1
 if nodes>CAP:raise EOFError
 tt=TT.get((bm,bk,wm,wk,side))
 if tt and tt[0]//4>=d:
  v=tt[1]
  a,b=(max(a,v),b) if tt[0]%4<2 else (a,min(b,v))
  if a>=b:return v
 ms=G(bm,bk,wm,wk,side)
 if not ms:return -MT-d
 if d<1 and not ms[0][1]:return EV(bm,bk,wm,wk,side)
 ms.sort(key=lambda mv:-(tt and mv[0]==tt[2] and MT or 0)-(mv[1].bit_count()+2*(mv[1]&(wk if not side else bk)).bit_count())*100-60*mv[2])
 nd=d-1 if d else 0;best=-MT-1;bmv=None
 for mv in ms:
  v=-AB(*A(bm,bk,wm,wk,side,mv),1-side,nd,-b,-a)
  if v>best:best=v;bmv=mv[0]
  if v>a:a=v
  if a>=b:break
 if d:TT[(bm,bk,wm,wk,side)]=(d*4+(1 if best>=b else 2),best,bmv)
 return best
def CH(bm,bk,wm,wk,side):
 global nodes;ms=G(bm,bk,wm,wk,side)
 if len(ms)<2:return ms and ms[0]
 best=ms[0];nodes=0;TT.clear()
 try:
  for d in range(30):
   a=-MT-1;bv=None
   for mv in ms:
    v=-AB(*A(bm,bk,wm,wk,side,mv),1-side,d-1,-MT-1,-a)
    if bv is None or v>bv:bv=v;best=mv
    if v>a:a=v
   ms.remove(best);ms.insert(0,best)
   if nodes>CAP:break
 except EOFError:pass
 return best
def PO(p,b):return json.load(U.urlopen(U.Request(os.environ.get("MAKEFUN_ENV_URL","")+p,data=json.dumps(b).encode(),headers={"content-type":"application/json"})))
def P(pos):
 f=pos.split();b=[0,0,0,0]
 for i,ch in enumerate(f[0]):
  if ch!='.':b['bBwW'.index(ch)]|=1<<(2*i+(i//4)%2)
 return *b,0 if f[1]=='b' else 1
if __name__=="__main__":
 while True:
  g=PO("/game",{})
  if g["status"]=="done":break
  while g["status"]=="your_move":
   mv=CH(*P(g["position"]));s="".join("abcdefgh"[x%8]+str(x//8+1) for x in mv[0]) if mv else ""
   if s not in g["legal_moves"]:s=g["legal_moves"][0]
   g=PO("/move",{"game":g["game"],"move":s})

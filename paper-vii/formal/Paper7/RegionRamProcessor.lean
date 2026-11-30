import Paper7.RegionRamSolve
/-! A fixed RAM controller with ordinary multitape subroutines. It reads
the actual flat stack, executes the original phase, interprets its empty
escape on the bit RAM, and writes the entire next flat stack. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.RamEngine
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Ram (instructions transfers readWire)

structure Handler where
  readHead:Routine
  install:Routine
  A:ℕ
  e:ℕ
  extract:∀s:Response,let x:=StackFile.current s.caller s.prior;let P:=A*(x.length+1)^e
    ∃t≤P,readHead.takes x s.caller t P
  follow_:∀s:Response,let P:=A*(s.reply.length+1)^e
    ∃t≤P,install.takes s.reply s.out t P

theorem handler:Nonempty Handler:=by
  let input:=fun s:Response=>StackFile.current s.caller s.prior
  have read:Prints input Response.caller:=(dropOne (fun _:Response=>false) (fun s:Response=>pair s.caller (stack s.prior))).first
  obtain ⟨D,o,J,j,get⟩:=read.computes
  obtain ⟨Z,z,H,h,apply_⟩:=StackFile.decoded.computes
  have p:PolyBound (fun n=>J*(n+1)^j+H*(n+1)^h):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=p;refine ⟨⟨⟨D,o⟩,⟨Z,z⟩,A,e,?_,?_⟩⟩
  · intro s;obtain ⟨t,ht,go⟩:=get s
    have fee:J*((input s).length+1)^j≤A*((input s).length+1)^e:=(Nat.le_add_right ..).trans (pay _)
    exact ⟨t,ht.trans fee,space_mono go fee⟩
  · intro s;obtain ⟨t,ht,go⟩:=apply_ s
    have fee:H*(s.reply.length+1)^h≤A*(s.reply.length+1)^e:=(Nat.le_add_left ..).trans (pay _)
    exact ⟨t,ht.trans fee,space_mono go fee⟩

inductive Bus (formatter:Routine) (m:Tables.Memory) (cells W:ℕ) (q:Word):Word→Word→ℕ→Prop
  | ordinary (value:Word) (live:value≠[]):Bus formatter m cells W q value value 0
  | read (wire:Word) (t:ℕ) (printed:formatter.takes q wire t W)
      (range_:∀k∈instructions wire,2^k.length≤cells):
      Bus formatter m cells W q [] (true::readWire m wire) (t+transfers wire)

def moveCost (stack event:Word) (before run_ bus after_:ℕ):ℕ:=
  before+run_+bus+after_+4*(stack.length+event.length+1)

def Move (h:Handler) (op formatter:Routine) (m:Tables.Memory) (cells W:ℕ) (src dst:Word) (t:ℕ):Prop:=
  src.head?=some false ∧ ∃q flag answer before run_ io after_,
    h.readHead.takes src q before W ∧ op.takes q flag run_ W ∧ Bus formatter m cells W q flag answer io ∧
    h.install.takes (pair answer src) dst after_ W ∧ t=moveCost src answer before run_ io after_

inductive Path (h:Handler) (op formatter:Routine) (m:Tables.Memory) (cells W:ℕ):Word→Word→ℕ→Prop
  | empty (x:Word):Path h op formatter m cells W x x 0
  | step {x next out t u}:Move h op formatter m cells W x next t→Path h op formatter m cells W next out u→
      Path h op formatter m cells W x out (t+u)

def shell (h:Handler) (L:ℕ):ℕ:=2*h.A*(3*L+3)^h.e+4*(2*L+1)+1

theorem signal {load:ℕ} (r:Reader load) (op:Routine) (m:Tables.Memory) (cells W:ℕ) (q:Word) (e:Event) (t:ℕ)
    (actual:RamFrames.Step (r.port m cells) op W q e t) (S:ℕ) (space_:W≤S):
    ∃flag j io,op.takes q flag j S ∧ Bus r.device m cells S q flag e.code io ∧ j+io≤t:=by
  rcases actual with normal|⟨y,u,rfl,mark,⟨wire,v,formed,fee,eq,addresses⟩,room,price⟩
  · exact ⟨e.code,t,0,space_mono normal space_,.ordinary _ (RamFrames.no_escape e),by omega⟩
  · change r.fee q≤W at room;change t=u+r.fee q at price
    subst y;exact ⟨[],u,_,space_mono mark space_,.read wire v (space_mono formed (room.trans space_)) addresses,by omega⟩

theorem tick {load:ℕ} (h:Handler) (op:Routine) (r:Reader load) (m:Tables.Memory) (cells W M L:ℕ)
    (v:Response) (src:(StackFile.current v.caller v.prior).length≤L) (out:v.event.code.length≤L)
    (enabled:RamFrames.Legal (r.port m cells) op M W v.caller v.event):
    let q:=StackFile.current v.caller v.prior;let P:=shell h L
    ∃t≤P*(1+RamFrames.time (r.port m cells) op W v.caller v.event),
    Move h op r.device m cells (P+W) q v.out t:=by
  let q:=StackFile.current v.caller v.prior;let P:=shell h L;let G:=h.A*(3*L+3)^h.e
  let time:=RamFrames.time (r.port m cells) op W v.caller v.event
  obtain ⟨flag,a,io,act,bus,spend⟩:=signal r op m cells W v.caller v.event time
    (RamFrames.realized _ enabled.2.2) (P+W) (Nat.le_add_left ..)
  obtain ⟨i,hi,get⟩:=h.extract v;obtain ⟨j,hj,put⟩:=h.follow_ v
  have len:v.reply.length≤3*L+1:=by rw [Response.reply,NativeDfsLeaf.Product.pair_size];omega
  have pf:h.A*(q.length+1)^h.e≤G:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [q];omega) _)
  have pg:h.A*(v.reply.length+1)^h.e≤G:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have fixed_:P=2*G+4*(2*L+1)+1:=by dsimp only [P,G,shell];ring
  change i≤h.A*(q.length+1)^h.e at hi
  have cl:4*(q.length+v.event.code.length+1)≤4*(2*L+1):=by dsimp only [q];omega
  have positive:0<P:=by omega
  have tm:time≤P*time:=Nat.le_mul_of_pos_left _ positive
  refine ⟨moveCost q v.event.code i a io j,?_,rfl,_,flag,v.event.code,i,a,io,j,
    space_mono get (show h.A*(q.length+1)^h.e≤P+W by omega),act,bus,
    space_mono put (show h.A*(v.reply.length+1)^h.e≤P+W by omega),rfl⟩
  change moveCost q v.event.code i a io j≤P*(1+time);rw [Nat.mul_add,Nat.mul_one];unfold moveCost;omega

end Paper7.RegionHierarchy.Deployment.Demand.RamEngine
#print axioms Paper7.RegionHierarchy.Deployment.Demand.RamEngine.tick

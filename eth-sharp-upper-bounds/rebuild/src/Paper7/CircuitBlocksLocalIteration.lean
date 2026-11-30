import Paper7.CircuitBlocksLocalWindow
import Paper7.CircuitBlocksReplayUnpack

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

structure Area (α:Type) where
  word:α
  acc:α
  origin:α
  port:α
  mask:α
  size:α

def area (W G B:Term k):Area (Term k):=
  let L:=W.plus (.constant 1);let a:=L.plus (.constant 2);let d:=a.plus L
  let u:=unitCount W G;let port:=(afterGrid (ownersAt G B) u B).plus B
  let mask:=port.plus u
  ⟨L,a,d,port,mask,(mask.plus W).plus (.constant 1)⟩

def iteration (W G K B J H:Term k):Family k:=
  let s:=area W G B
  let test:=testProgram s.size W G K B J s.port s.mask
  let flag:=s.origin.plus (sites s.size W G K B).result
  .seq (shifted test s.origin) (twoCounters s.word s.acc H (s.origin.plus s.mask) flag)

def board (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g):Area ℕ:=
  let L:=w+1;let a:=L+2;let d:=a+L
  let port:=(sourceFile O p o).length+Code.width w g;let m:=port+(w+g)
  ⟨L,a,d,port,m,m+w+1⟩

theorem area_value (W G B:Term k) (v:Fin k→ℕ) (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g)
    (wi:W.eval v=w) (gs:G.eval v=g) (bw:B.eval v=Code.width w g) (room:b≤2^Code.width w g):
    let s:=area W G B;let z:=board O p o
    s.word.eval v=z.word ∧ s.acc.eval v=z.acc ∧ s.origin.eval v=z.origin ∧
    s.port.eval v=z.port ∧ s.mask.eval v=z.mask ∧ s.size.eval v=z.size:=by
  have sz:=(source_shape O p o room).2.2.2;have u:(unitCount W G).eval v=w+g:=congrArg₂ Nat.add wi gs
  have src:(afterGrid (ownersAt G B) (unitCount W G) B).eval v=(sourceFile O p o).length:=by
    rw [after_value,(position_values G B v gs bw).2,u,bw,sz]
  simp only [area,board,Term.plus,Term.eval,Bin.eval,wi,bw,src,u];trivial

structure Live (z:Area ℕ) (h n x:ℕ) (m m0:ℤ→Bool):Prop where
  counter:Number m z.acc z.word n
  mask:Number m (z.origin+z.mask) h x
  keep : ∀ i < z.origin + z.size, i ≠ 0 → (i < z.acc ∨ z.acc + z.word ≤ i) →
    (i < z.origin + z.mask ∨ z.origin + z.mask + h ≤ i) → m i = m0 i

theorem repeat_step (W G K B J H:Term k) (v:Fin k→ℕ) (m m0:ℤ→Bool) (O:Owners w g b) (p:Program (Gate (Fin w)) g)
    (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool) (x:ℕ) (small:x<2^hidden O p j)
    (wi:W.eval v=w) (gs:G.eval v=g) (bs:K.eval v=b) (bw:B.eval v=Code.width w g) (id_:J.eval v=j.val)
    (hs:H.eval v=hidden O p j) (room:b≤2^Code.width w g)
    (original:∀i,i<(sourceFile O p o).length→m0 ((board O p o).origin+i:ℕ)=memory (sourceFile O p o) i)
    (ports:∀i:Fin (arity O p j),m0 ((board O p o).origin+((board O p o).port+i.val):ℕ)=Y i)
    (state:Live (board O p o) (hidden O p j) (tally O p j o Y x) x m m0):
    let out:=rows 0 m ((iteration W G K B J H).rows v)
    out 0=decide (x+1=2^hidden O p j) ∧ Live (board O p o) (hidden O p j) (tally O p j o Y (x+1)) (x+1) out m0:=by
  let s:=area W G B;let z:=board O p o
  change Live z _ _ _ _ _ at state
  obtain ⟨l,a,d,r,ms,n⟩:=area_value W G B v O p o wi gs bw room
  change s.word.eval v=z.word at l;change s.acc.eval v=z.acc at a;change s.origin.eval v=z.origin at d
  change s.port.eval v=z.port at r;change s.mask.eval v=z.mask at ms;change s.size.eval v=z.size at n
  have eqL:z.word=w+1:=rfl;have aa:z.acc=z.word+2:=rfl;have dd:z.origin=z.acc+z.word:=rfl
  have pr:z.port=(sourceFile O p o).length+Code.width w g:=rfl
  have mm:z.mask=z.port+(w+g):=rfl;have sz:z.size=z.mask+w+1:=rfl
  have yb:arity O p j≤w+g:=Ordinal.bound _ _;have hb:hidden O p j≤w:=Ordinal.bound _ _
  have src:(sourceFile O p o).length≤s.size.eval v:=by omega
  let T:=testProgram s.size W G K B J s.port s.mask;let mid:=rows 0 m ((shifted T s.origin).rows v)
  let flag:=s.origin.plus (sites s.size W G K B).result
  have loaded (i:ℕ) (hi:i<(sourceFile O p o).length):m (s.origin.eval v+i:ℕ)=memory (sourceFile O p o) i:=by
    rw [d];exact (state.keep _ (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans (original i hi)
  have rowBits (i:Fin (arity O p j)):m (s.origin.eval v+(s.port.eval v+i.val):ℕ)=Y i:=by
    rw [d,r];have hi:=i.isLt;exact (state.keep _ (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))).trans (ports i)
  have xs (i:Fin (hidden O p j)):m (s.origin.eval v+(s.mask.eval v+i.val):ℕ)=digits _ x i:=by
    rw [d,ms,←Nat.add_assoc];exact state.mask i
  obtain ⟨right_,kept_,limit_⟩:=tested_window s.origin s.size W G K B J s.port s.mask v m O p j o Y (digits _ x) wi gs bs bw id_ room src
    (by omega) (by omega) loaded rowBits xs
  have value:mid (flag.eval v)=verdict O p j o Y (digits _ x):=right_
  have kept:agree (z.origin+z.size) mid m:=by simpa only [d,n] using kept_
  have limit:z.origin+z.size≤flag.eval v:=by change _≤s.origin.eval v+_;rwa [←d,←n]
  have stored:Number mid (s.acc.eval v) (s.word.eval v) (tally O p j o Y x):=by
    rw [a,l];intro i;have hi:=i.isLt;exact (kept _ (by omega)).trans (state.counter i)
  have masked:Number mid ((s.origin.plus s.mask).eval v) (H.eval v) x:=by
    change Number mid (s.origin.eval v+s.mask.eval v) _ _;rw [d,ms,hs];intro i;have hi:=i.isLt
    exact (kept _ (by omega)).trans (state.mask i)
  have max_:2^hidden O p j≤2^w:=Nat.pow_le_pow_right (by decide) hb
  have wide:2^w≤2^z.word:=Nat.pow_le_pow_right (by decide) (by omega)
  have tally_:tally O p j o Y x<2^s.word.eval v:=by rw [l];exact (tally_le O p j o Y x).trans_lt (small.trans_le (max_.trans wide))
  have address:(s.origin.plus s.mask).eval v=z.origin+z.mask:=congrArg₂ Nat.add d ms
  obtain ⟨stop,mask_,sum_,outside⟩:=counted_step s.word s.acc H (s.origin.plus s.mask) flag v mid (tally O p j o Y x) x tally_
    (by rwa [hs]) (by omega) (by rw [address];omega) (by rw [address];omega) (by rw [address,hs];omega) stored masked
  simp only [iteration,Family.rows,rows_append]
  rw [hs] at stop;rw [hs,address] at mask_;rw [a,l,value,←tally_succ] at sum_
  refine ⟨stop,⟨sum_,mask_,?_⟩⟩
  intro i hi nz sumAway maskAway
  change i<z.origin+z.size at hi
  exact (outside i (by omega) nz (by rwa [a,l]) (by rwa [address,hs])).trans
    ((kept i hi).trans (state.keep i hi nz sumAway maskAway))

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.repeat_step


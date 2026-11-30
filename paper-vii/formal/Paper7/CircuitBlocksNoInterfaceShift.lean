import Paper7.CircuitBlocksNoInterfaceFile

namespace Paper7.CircuitBlocks.Boundary.NoInterface
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages.Preparation BlockEntry
open QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

def shiftArea (W G B H:Term k):Area (Term k):=
  let z:=area W G B
  {z with word:=H.plus (.constant 1),acc:=z.acc.plus (W.minus H)}

def adjusted (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g):Area ℕ:=
  let z:=board O p o
  {z with word:=hidden O p j+1,acc:=z.acc+(w-hidden O p j)}

def advance (W G K B J H:Term k):Family k:=
  let s:=shiftArea W G B H
  .seq (shifted (testProgram s.size W G K B J s.port s.mask) s.origin)
    (twoCounters s.word s.acc H (s.origin.plus s.mask) (s.origin.plus (sites s.size W G K B).result))

theorem adjusted_value (W G B H:Term k) (v:Fin k→ℕ) (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g)
    (wi:W.eval v=w) (gs:G.eval v=g) (bw:B.eval v=Code.width w g) (hs:H.eval v=hidden O p j) (room:b≤2^Code.width w g):
    let s:=shiftArea W G B H;let z:=adjusted O p j o
    s.word.eval v=z.word ∧ s.acc.eval v=z.acc ∧ s.origin.eval v=z.origin ∧
    s.port.eval v=z.port ∧ s.mask.eval v=z.mask ∧ s.size.eval v=z.size:=by
  obtain ⟨_,a,d,r,m,n⟩:=area_value W G B v O p o wi gs bw room
  refine ⟨congrArg (·+1) hs,?_,d,r,m,n⟩
  change (area W G B).acc.eval v+(W.eval v-H.eval v)=(board O p o).acc+(w-hidden O p j)
  rw [a,wi,hs]

theorem shifted_step (W G K B J H:Term k) (v:Fin k→ℕ) (m m0:ℤ→Bool) (O:Owners w g b) (p:Program (Gate (Fin w)) g)
    (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool) (x:ℕ) (small:x<2^hidden O p j)
    (wi:W.eval v=w) (gs:G.eval v=g) (bs:K.eval v=b) (bw:B.eval v=Code.width w g) (id_:J.eval v=j.val)
    (hs:H.eval v=hidden O p j) (room:b≤2^Code.width w g)
    (original:∀i,i<(sourceFile O p o).length→m0 ((adjusted O p j o).origin+i:ℕ)=memory (sourceFile O p o) i)
    (ports:∀i:Fin (arity O p j),m0 ((adjusted O p j o).origin+((adjusted O p j o).port+i.val):ℕ)=Y i)
    (state:Live (adjusted O p j o) (hidden O p j) (tally O p j o Y x) x m m0):
    let out:=rows 0 m ((advance W G K B J H).rows v)
    out 0=decide (x+1=2^hidden O p j) ∧ Live (adjusted O p j o) (hidden O p j) (tally O p j o Y (x+1)) (x+1) out m0:=by
  let s:=shiftArea W G B H;let z:=adjusted O p j o
  change Live z _ _ _ _ _ at state
  obtain ⟨l,a,d,r,ms,n⟩:=adjusted_value W G B H v O p j o wi gs bw hs room
  change s.word.eval v=z.word at l;change s.acc.eval v=z.acc at a;change s.origin.eval v=z.origin at d
  change s.port.eval v=z.port at r;change s.mask.eval v=z.mask at ms;change s.size.eval v=z.size at n
  have hb:hidden O p j≤w:=Ordinal.bound _ _
  have eqL:z.word=hidden O p j+1:=rfl
  have aa:z.acc=w+1+2+(w-hidden O p j):=rfl
  have origin_:z.origin=w+1+2+(w+1):=rfl
  have dd:z.origin=z.acc+z.word:=by omega
  have pr:z.port=(sourceFile O p o).length+Code.width w g:=rfl
  have mm:z.mask=z.port+(w+g):=rfl;have sz:z.size=z.mask+w+1:=rfl
  have yb:arity O p j≤w+g:=Ordinal.bound _ _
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
  have wide:2^hidden O p j≤2^z.word:=Nat.pow_le_pow_right (by decide) (by omega)
  have tally_:tally O p j o Y x<2^s.word.eval v:=by rw [l];exact (tally_le O p j o Y x).trans_lt (small.trans_le wide)
  have address:(s.origin.plus s.mask).eval v=z.origin+z.mask:=congrArg₂ Nat.add d ms
  obtain ⟨stop,mask_,sum_,outside⟩:=counted_step s.word s.acc H (s.origin.plus s.mask) flag v mid (tally O p j o Y x) x tally_
    (by rwa [hs]) (by omega) (by rw [address];omega) (by rw [address];omega) (by rw [address,hs];omega) stored masked
  simp only [advance,Family.rows,rows_append]
  rw [hs] at stop;rw [hs,address] at mask_;rw [a,l,value,←tally_succ] at sum_
  refine ⟨stop,⟨sum_,mask_,?_⟩⟩
  intro i hi nz sumAway maskAway
  change i<z.origin+z.size at hi
  exact (outside i (by omega) nz (by rwa [a,l]) (by rwa [address,hs])).trans
    ((kept i hi).trans (state.keep i hi nz sumAway maskAway))

end Paper7.CircuitBlocks.Boundary.NoInterface
#print axioms Paper7.CircuitBlocks.Boundary.NoInterface.shifted_step

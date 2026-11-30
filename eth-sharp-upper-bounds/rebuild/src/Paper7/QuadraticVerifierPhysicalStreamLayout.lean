import Paper7.QuadraticVerifierPhysicalWeightedRun
import Paper7.QuadraticVerifierPhysicalAccumulator
import Paper7.QuadraticVerifierPhysicalMaskBits

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Cuboid Interpreter
open FinitePrecision

def masks (n r : ℕ):=1+r*polyCells n
def acc (n r : ℕ):=masks n r+r
def width (n r : ℕ):=n+r+1
def base (n r : ℕ):=acc n r+width n r
def current (n r : ℕ):=rowBase (base n r) n r
def scratch (n r : ℕ):=slot (current n r) n (n+1)
def masksT (N R : Term k):=(.constant 1 : Term k).plus (R.times (widthT N))
def accT (N R : Term k):=(masksT N R).plus R
def countWidth (N R : Term k):=successor (N.plus R)
def baseT (N R : Term k):=(accT N R).plus (countWidth N R)
def currentT (N R : Term k):=blendAt N (baseT N R) R
def scratchT (N R : Term k):=slotT (currentT N R) N (successor N)

@[simp] theorem masks_eq (N R : Term k) (v : Fin k→ℕ):(masksT N R).eval v=masks (N.eval v) (R.eval v):=by
  simp only [masksT,masks,Term.plus,Term.eval,Bin.eval,Term.times_value,width_value]
@[simp] theorem acc_eq (N R : Term k) (v : Fin k→ℕ):(accT N R).eval v=acc (N.eval v) (R.eval v):=by
  change (masksT N R).eval v+R.eval v=_;rw [masks_eq];rfl
@[simp] theorem width_eq (N R : Term k) (v : Fin k→ℕ):(countWidth N R).eval v=width (N.eval v) (R.eval v):=rfl
@[simp] theorem base_eq (N R : Term k) (v : Fin k→ℕ):(baseT N R).eval v=base (N.eval v) (R.eval v):=by
  change (accT N R).eval v+(countWidth N R).eval v=_;rw [acc_eq,width_eq];rfl
@[simp] theorem current_eq (N R : Term k) (v : Fin k→ℕ):(currentT N R).eval v=current (N.eval v) (R.eval v):=by
  rw [currentT,blend_eq,base_eq];rfl
@[simp] theorem scratch_eq (N R : Term k) (v : Fin k→ℕ):(scratchT N R).eval v=scratch (N.eval v) (R.eval v):=by
  rw [scratchT,slot_eq,current_eq];rfl

theorem before (n r : ℕ):base n r≤scratch n r:=by
  change base n r≤(base n r+r*polyCells n)+(n+1)*(polyCells n+(n+1));omega
theorem sign_space (n r : ℕ):slot (current n r) n n<scratch n r:=by
  rw [scratch,following,room];omega

structure State (m : ℤ→Bool) (qs : List (Poly n)) (j : ℕ):Prop where
  original : Bank m (base n qs.length) 1 qs
  key : Mask m (base n qs.length) (masks n qs.length) (character qs.length j)
  total : NativeBinary.view m (acc n qs.length) (width n qs.length)=NativeBinary.encode (width n qs.length) ((partialSum qs.get j:ℤ):Word (width n qs.length))

def prepare (N R : Term k):Family k:=
  .seq (mix N R (.constant 1) (masksT N R) (baseT N R)) (program (currentT N R) N)

theorem prepared (N R : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (qs : List (Poly n)) (j : ℕ)
    (nv:N.eval v=n) (rv:R.eval v=qs.length) (start:State old qs j):
    let m:=rows 0 old ((prepare N R).rows v);let q:=weighted qs.get (character qs.length j)
    Final m (current n qs.length) n (conclude n q (some 0)) ∧ agree (base n qs.length) m old:=by
  let r:=qs.length;let q:=weighted qs.get (character r j)
  let incoming:=mix N R (.constant 1) (masksT N R) (baseT N R);let mid:=rows 0 old (incoming.rows v)
  have b:(baseT N R).eval v=base n r:=by rw [base_eq,nv,rv]
  have a:(currentT N R).eval v=current n r:=by rw [current_eq,nv,rv]
  have mix_:=assembled N R (.constant 1) (masksT N R) (baseT N R) v old qs (character r j) nv rv
    (by rw [b];exact start.original) (by rw [b,masks_eq,nv,rv];exact start.key)
  have row:Stored mid ((currentT N R).eval v+polyCells n) ((currentT N R).eval v) q:=by
    rw [a];have prev:=mix_.1;rw [b,row_next] at prev;exact prev
  have calc_:=program_value (currentT N R) N v mid q nv row
  have room_:base n r≤(currentT N R).eval v+polyCells n:=by rw [a];dsimp [current,rowBase];omega
  have oldData:agree (base n r) (rows 0 mid ((program (currentT N R) N).rows v)) old:=by
    intro i h;exact (calc_.2 i (h.trans_le room_)).trans (mix_.2 i (b ▸ h))
  have result:=calc_.1;rw [a] at result
  simpa only [prepare,Family.rows,Flat.rows_append] using And.intro result oldData

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Stream
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Stream.prepared


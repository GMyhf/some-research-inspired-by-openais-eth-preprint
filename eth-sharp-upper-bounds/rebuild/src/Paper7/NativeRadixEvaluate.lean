import Paper7.NativeMonicHornerProgram
import Paper7.NativeRadixBias
import Paper7.AlgebraPermissionGaussianNegate

namespace Paper7.NativeRadixEvaluate
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree FinitePrecision
  CircuitLanguages.Preparation NativeComplexity.IntegerWeightCode

theorem linear_modulus (base:ℤ) (xs:List ℤ):
    NativeMonicHorner.reduce (fun _:Fin 1=>-base) xs 0=evalDigits base xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rw [NativeMonicHorner.reduce,NativeMonicHorner.insert_zero]
    change x-NativeMonicHorner.reduce (fun _:Fin 1=>-base) xs 0*(-base)=_
    rw [ih,evalDigits]
    ring

def powerWord (b w d:Term h):Family h:=ResidueSlices.paint w d
  (.branch (ResidueSlices.index h) b.up (.fixed true) (.fixed false))

theorem power_written (b w d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool):
    let out:=rows 0 m ((powerWord b w d).rows v)
    view out (d.eval v) (w.eval v)=BitStream.low (w.eval v) (2^b.eval v) [] ∧
      ∀j:ℕ,j<d.eval v → out j=m j:=by
  let f:Formula (h+1):=.branch (ResidueSlices.index h) b.up (.fixed true) (.fixed false)
  have safe:∀j<w.eval v,f.safe (extend v j) (d.eval v):=by
    intro j _
    simp only [f,Formula.safe,Formula.tree]
    split_ifs <;> trivial
  have written:=ResidueSlices.painted w d f v m safe
  refine ⟨(low_at ..).mpr ?_,written.2⟩
  intro i
  apply (written.1 i).trans
  simp only [f,UniformTableau.branch_value,Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  change (if i.val=b.eval v then true else false)=(2^b.eval v).testBit i.val
  rw [Nat.testBit_two_pow]
  by_cases eq_:i.val=b.eval v <;> simp [eq_,eq_comm]

def flag (w d:Term h):Term h:=d.plus w
def negativeBase (w d:Term h):Term h:=(flag w d).plus (.constant 1)
def coefficient (w d:Term h):Term h:=PermissionGaussianNegate.oT w (negativeBase w d)
def answer (w d:Term h):Term h:=(coefficient w d).plus w
def prepare (b w d:Term h):Family h:=
  .seq (powerWord b w d)
    (.seq (gateTemplate (.constant 0) (.constant 0) (flag w d) (fun _ _=>true))
      (PermissionGaussianNegate.emit w d (flag w d) (negativeBase w d)))
def program (b w data N d:Term h):Family h:=
  .seq (prepare b w d) (NativeMonicHorner.program w (.constant 0) (coefficient w d) (answer w d) data N)

theorem prepared (b w d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool):
    let out:=rows 0 m ((prepare b w d).rows v)
    view out ((coefficient w d).eval v) (w.eval v)=encode (w.eval v) (-((2^b.eval v:ℕ):ℤ):Word (w.eval v)) ∧
      ∀j:ℕ,j<d.eval v → out j=m j:=by
  let s:=rows 0 m ((powerWord b w d).rows v)
  let t:=writeRow 0 s (gate 0 0 ((flag w d).eval v) (fun _ _=>true))
  have fv:(flag w d).eval v=d.eval v+w.eval v:=rfl
  have nv:(negativeBase w d).eval v=d.eval v+w.eval v+1:=rfl
  have one:=power_written b w d v m
  have prior:∀j:ℕ,j<d.eval v+w.eval v → t j=s j:=by
    intro j hj
    simp only [t,gate_value,fv,if_neg (by omega:(j:ℤ)≠((d.eval v+w.eval v:ℕ):ℤ))]
  have bits:view t (d.eval v) (w.eval v)=encode (w.eval v) ((2^b.eval v:ℕ):Word (w.eval v)):=
    ((below_view s t (d.eval v+w.eval v) _ _ prior le_rfl).trans one.1).trans (encode_cast _ _).symm
  have flag_:t ((flag w d).eval v)=true:=by simp only [t,gate_value,if_true]
  have compute:=PermissionGaussianNegate.word (w.eval v) (d.eval v) ((flag w d).eval v) ((negativeBase w d).eval v)
    t ((2^b.eval v:ℕ):Word (w.eval v)) (by omega) (by omega) bits
  simp only [flag_,if_true] at compute
  have loc:(coefficient w d).eval v=PermissionGaussianNegate.out (w.eval v) ((negativeBase w d).eval v):=by
    simp only [coefficient,PermissionGaussianNegate.oT,PermissionGaussianNegate.mT,Term.plus,Term.eval,Bin.eval,
      Term.times_value,PermissionGaussianNegate.out,PermissionGaussianNegate.mux,PermissionGaussianNegate.scratch]
  simp only [prepare,Family.rows,rows_append,gateTemplate,rows,PermissionGaussianNegate.printed,loc]
  refine ⟨?_,?_⟩
  · simpa only [Int.cast_neg,Int.cast_natCast] using compute
  · intro j hj
    exact (PermissionGaussianNegate.before _ _ _ _ t j (by omega)).trans
      ((prior j (by omega)).trans (one.2 j hj))

end Paper7.NativeRadixEvaluate
#print axioms Paper7.NativeRadixEvaluate.prepared

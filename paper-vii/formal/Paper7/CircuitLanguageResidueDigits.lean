import Paper7.CircuitLanguageResidueSlices
import Paper7.CircuitLanguageResidueReadback
import Paper7.AlgebraPermissionUniversalPascalTemplate
import Paper7.AlgebraPermissionUniversalPascalFence

/-! A two-column Pascal rectangle writes the actual binary digits of
the public loop index. Its second column in row n-1 is n, so the
template need not treat binary digits as primitive address operations. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueDigits
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open PermissionUniversalPascal

def pred (n : Term k):=n.minus (.constant 1)
def pos (n : Term k):=inc (pred n)
def code (s n b : Term k):=ResiduePlacement.shift (publicGrid s (.constant 1) (pred n)) (inc b)
def place (s n b : Term k):=(inc b).plus (address s (.constant 1) (pred n) (.constant 1))
def limit (s n b : Term k):=(inc b).plus (address s (.constant 1) (pos n) (.constant 0))
def label (n d i : Term k):Formula k:=.branch n (.constant 0) (.fixed false) (.bit (d.plus i))

theorem space (s n b : Term k) (v : Fin k→ℕ) :
    (place s n b).eval v+(s.eval v+1)≤(limit s n b).eval v ∧ b.eval v<(limit s n b).eval v:=by
  have fit:=in_array (s.eval v) 1 ((pred n).eval v) ((pred n).eval v) 1 le_rfl le_rfl
  simp only [place,limit,Term.plus,Term.eval,Bin.eval,address_eval,inc_eval,pos]
  change addr (s.eval v) 1 ((pred n).eval v) 1+(s.eval v+1)≤addr (s.eval v) 1 (((pred n).eval v)+1) 0 at fit
  constructor <;> omega

theorem actual (s n b : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) :
    let M:=rows 0 m ((code s n b).rows v)
    (∀i : Fin (s.eval v+1),n.eval v≠0 →
      M ((place s n b).eval v+i:ℕ)=(n.eval v).testBit i) ∧
      ∀i : ℕ,i≤b.eval v→ M i=m i:=by
  let w:=s.eval v
  let j:=(pred n).eval v
  let a:=(inc b).eval v
  let d:=addr w 1 j 1
  let M:=rows 0 m ((code s n b).rows v)
  have ⟨computed,old⟩:=ResiduePlacement.computed (publicGrid s (.constant 1) (pred n)) (inc b) v m
  have read_:=grid_value w 1 j j (ResiduePlacement.suffix a m) le_rfl 1 le_rfl
  constructor
  · intro i nz
    have form : num j 1=n.eval v:=by
      have val_ : j=n.eval v-1:=rfl
      rw [num,Nat.choose_succ_self_right,val_];omega
    rw [form] at read_
    have bit:=(low_at ..).mp read_ i
    have dst : (place s n b).eval v=a+d:=by simp only [place,Term.plus,Term.eval,Bin.eval,address_eval];rfl
    rw [dst,Nat.add_assoc]
    apply (computed (d+i.val)).trans
    rw [public_rows];exact bit
  · intro i hi;exact old i (by rw [inc_eval];omega)

theorem label_bit (n d i : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (read_ : n.eval v≠0→m (d.eval v+i.eval v:ℕ)=(n.eval v).testBit (i.eval v)) :
    (label n d i).value v m=(n.eval v).testBit (i.eval v):=by
  rw [label,UniformTableau.branch_value]
  by_cases z:n.eval v=0
  · simp [z,Term.eval,Formula.value,Formula.tree,Expr.value]
  · rw [if_neg (by exact z),UniformTableau.bit_value];exact read_ z
theorem label_safe (n d i : Term k) (v : Fin k→ℕ) (S : ℕ)
    (fits : d.eval v+i.eval v<S) : (label n d i).safe v S:=
  UniformTableau.branch_safe _ _ _ _ _ _ trivial fits

end Paper7.CircuitLanguages.Preparation.ResidueDigits
#print axioms Paper7.CircuitLanguages.Preparation.ResidueDigits.actual


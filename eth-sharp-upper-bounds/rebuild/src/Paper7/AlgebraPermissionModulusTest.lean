import Paper7.AlgebraPermissionModulusPredicate
import Paper7.AlgebraPermissionModulusDigits

/-! Certificates for bounded predicate evaluation carry both the
literal tape-read bound and the bit returned. Each is derived from
the previously generated mask bank. -/
namespace Paper7.PermissionModulusTest
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter PermissionModulusPredicate PermissionModulusFold
def Correct (p:Test k) (v:Fin k→ℕ) (N:ℕ) (raw:ℤ→Bool) (bit:Bool):Prop:=p.safe v N ∧ p.value v raw=bit
def Data (e Q:ℕ) (raw:ℤ→Bool):Prop:=∀a j,a<Q → j<e → raw (PermissionModulusDigits.dest e a+j:ℕ)=a.testBit j

theorem yes (a:Bool) (v:Fin k→ℕ) (N:ℕ) (raw:ℤ→Bool):Correct (.fixed a) v N raw a:=⟨trivial,rfl⟩
theorem pair (op:Bool→Bool→Bool) {a b:Test k} {v:Fin k→ℕ} {N:ℕ} {raw:ℤ→Bool} {x y:Bool}
    (hx:Correct a v N raw x) (hy:Correct b v N raw y):Correct (.binary op a b) v N raw (op x y):=
  ⟨⟨hx.1,hy.1⟩,congrArg₂ op hx.2 hy.2⟩
theorem branch {a b:Term k} {p q:Test k} {v:Fin k→ℕ} {N:ℕ} {raw:ℤ→Bool} {val:Bool}
    (x:a.eval v=b.eval v → Correct p v N raw val) (y:a.eval v≠b.eval v → Correct q v N raw val):
    Correct (.branch a b p q) v N raw val:=by
  by_cases h:a.eval v=b.eval v
  · simpa only [Correct,Test.safe,Test.value,if_pos h] using x h
  · simpa only [Correct,Test.safe,Test.value,if_neg h] using y h

theorem folds (op:Bool→Bool→Bool) (init:Bool) {f g:ℕ→Bool} (n:ℕ) (eq:∀j,j<n → f j=g j):
    fold op init f n=fold op init g n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [fold,fold,ih (fun j hj=>eq j (by omega)),eq n (by omega)]
theorem sweep (op:Bool→Bool→Bool) (init:Bool) (n:Term k) {p:Test (k+1)} {v:Fin k→ℕ} {N:ℕ} {raw:ℤ→Bool}
    (f:ℕ→Bool) (h:∀j,j<n.eval v → Correct p (extend v j) N raw (f j)):
    Correct (.sweep n op init p) v N raw (fold op init f (n.eval v)):=⟨fun j hj=>(h j hj).1,
      folds op init _ (fun j hj=>(h j hj).2)⟩

def index:Term (k+1):=.var (Fin.last k)
@[simp] theorem idx (v:Fin k→ℕ) (j:ℕ):index.eval (extend v j)=j:=by simp [index,Term.eval,extend]
def digitT (e a j:Term k):Test k:=
  .branch ((j.plus (.constant 1)).minus e) (.constant 0) (.word ((PermissionModulusDigits.destT e a).plus j)) (.fixed false)
theorem digit (e a j:Term k) (v:Fin k→ℕ) (Q:ℕ) (raw:ℤ→Bool) (data:Data (e.eval v) Q raw) (ok:a.eval v<Q):
    Correct (digitT e a j) v (PermissionModulusDigits.dest (e.eval v) Q) raw
      (if j.eval v<e.eval v then (a.eval v).testBit (j.eval v) else false):=by
  let E:=e.eval v;let A:=a.eval v;let J:=j.eval v
  apply branch
  · intro test;change J+1-E=0 at test
    have room:J<E:=by omega
    rw [if_pos room]
    simp only [Correct,Test.safe,Test.value,PermissionModulusDigits.destT,Term.plus,Term.times_value,Term.eval,Bin.eval]
    refine ⟨?_,data A J ok room⟩
    change E+E*A+J<E+E*Q
    have ord:A<Q:=ok;have limit:=Nat.mul_le_mul_left E ord;rw [Nat.mul_succ] at limit;omega
  · intro test;change J+1-E≠0 at test
    have outside:¬J<E:=by omega
    rw [if_neg outside];exact yes false v _ raw
#print axioms digit
end Paper7.PermissionModulusTest

import Paper7.FinitePrecisionErrorBinaryCompiler
import Paper7.FinitePrecisionErrorTrace

/-! The compiled public-shift words approximate the exact field trace
at their declared precisions. Integer division is connected to genuine
field division only when the source's divisibility premise holds. -/

namespace Paper7.NumericalPrecision.BinaryTrace
open SharedCircuit WordSimulation BinaryPanel
variable {I K : Type} [Field K] [CharZero K] {P n : ℕ}

def Op.field (x : I→K) (g : Op I n) (old : Fin n→K) : K :=
  match g with
  | .input i=>x i
  | .constant z=>(z:K)
  | .ring .add i j=>old i+old j
  | .ring .sub i j=>old i-old j
  | .ring .mul i j=>old i*old j
  | .shift i s=>old i/(2:K)^s

def Op.Legal (g : Op I n) (old : Fin n→ℤ) : Prop :=
  match g with
  | .shift i s=>(2:ℤ)^s∣old i
  | _=>True

theorem Op.field_integer (g : Op I n) (x : I→ℤ) (old : Fin n→ℤ) (legal : g.Legal old) :
    g.field (fun i=>(x i:K)) (fun i=>(old i:K))=(g.integer x old:K) := by
  cases g with
  | input i=>rfl
  | constant z=>rfl
  | ring op i j=>cases op <;> simp [Op.field,Op.integer,arithmetic]
  | shift i s=>
    have exactDiv:(old i/(2:ℤ)^s)*(2:ℤ)^s=old i:=Int.ediv_mul_cancel legal
    change (old i:K)/(2:K)^s=((old i/(2:ℤ)^s:ℤ):K)
    symm
    apply (eq_div_iff (pow_ne_zero _ (by norm_num : (2:K)≠0))).mpr
    exact_mod_cast exactDiv

def Gate.field (x : I→K) (g : Gate I P n) (old : Fin n→K) : K := g.operation.field x old

def Legal : {n : ℕ}→Program (Gate I P) n→(I→ℤ)→Prop
  | _,.empty,_=>True
  | _,.push p g,x=>Legal p x ∧ g.operation.Legal (p.run (Gate.integer x))

theorem field_integer (p : Program (Gate I P) n) (x : I→ℤ) (legal : Legal p x) :
    p.run (Gate.field (fun i=>(x i:K)))=fun i=>((p.run (Gate.integer x) i:ℤ):K) := by
  induction p with
  | empty=>funext i;exact i.elim0
  | push p g ih=>
    have old:=ih legal.1
    funext i;refine Fin.cases ?_ (fun i=>congrFun old i) i
    change g.operation.field (fun i=>(x i:K)) (p.run (Gate.field (fun i=>(x i:K))))=_
    rw [old]
    exact g.operation.field_integer x _ legal.2

omit [CharZero K] in
theorem at_integer (v : Val (K:=K)) (z : ℤ) : At v 0 (z:K) := by
  have naturals (m : ℕ) : At v 0 (m:K):=by
    induction m with
    | zero=>simpa only [Nat.cast_zero] using at_zero v 0
    | succ m ih=>
      simpa only [Nat.cast_add,Nat.cast_one] using at_add v ih (show At v 0 (1:K) by simp [At])
  cases z with
  | ofNat m=>simpa using naturals m
  | negSucc m=>simpa only [Int.cast_negSucc] using at_neg v (naturals (m+1))

theorem congruence_error (v : Val (K:=K)) (two : v 2=(1:WithTop ℤ))
    (w : ℕ) (a b : ℤ) (h : a≡b [ZMOD (2:ℤ)^w]) : Error v (w:ℤ) (a:K) (b:K) := by
  obtain ⟨k,hk⟩:=h.symm.dvd
  have identity:(a:K)-(b:K)=(2:K)^w*(k:K):=by exact_mod_cast hk
  have power:At v (w:ℤ) ((2:K)^w):=by
    unfold At
    rw [v.map_pow,two]
    norm_cast
    simp
  unfold Error
  rw [identity]
  simpa only [add_zero] using at_mul v power (at_integer v k)

def outputWord (p : Program (Gate I P) n) (x : I→ℤ) (i : Fin n) : BitVec P :=
  bitWord (fun b=>(compile p).run (fun q=>enc P (x q.1) q.2) (i,b))

theorem outputWord_value (p : Program (Gate I P) n) (x : I→ℤ) (i : Fin n) :
    outputWord p x i=p.run (Gate.word (fun j=>BitVec.ofInt P (x j))) i := by
  unfold outputWord enc
  have compiled:=compile_value p (fun j=>BitVec.ofInt P (x j))
  simp only [compiled]
  exact bitWord_bits _

theorem compiled_field_error (p : Program (Gate I P) n) (adequate : Adequate p)
    (v : Val (K:=K)) (two : v 2=(1:WithTop ℤ)) (x : I→ℤ) (legal : Legal p x) (i : Fin n) :
    Error v (widths p i:ℤ) (repr (outputWord p x i):K)
      (p.run (Gate.field (fun j=>(x j:K))) i) := by
  rw [field_integer p x legal,outputWord_value]
  exact congruence_error v two _ _ _ (run_correct p adequate x i)

#print axioms field_integer
#print axioms congruence_error
#print axioms compiled_field_error
end Paper7.NumericalPrecision.BinaryTrace

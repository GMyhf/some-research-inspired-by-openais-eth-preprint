import Paper7.QuantumMarginalCoordinates

/-! Check the two-column or four-column Gram matrices in signed integral
coordinates. This covers the controlled-H idle block and every phase
gate before any global state normalization is used. -/
namespace Paper7.QuantumIsometry
open QuantumCyclotomic QuantumGates QuantumSegments QuantumFrontier QuantumCircuit
open scoped BigOperators
def integer (n:ℕ):Word:=⟨n,0,0,0⟩
theorem val_int (n:ℕ):value (integer n)=(n:ℂ):=by apply Complex.ext <;>simp [integer,value]
def inner₁ (g:Single) (a b:Bool):Word:=add
  (mul (conj (single g false a)) (single g false b)) (mul (conj (single g true a)) (single g true b))
def dotAt (g:Double) (a b:Pair) (c d:Bool):Word:=mul (conj (pair g (c,d) a)) (pair g (c,d) b)
def inner₂ (g:Double) (a b:Pair):Word:=add (add (dotAt g a b false false) (dotAt g a b false true))
  (add (dotAt g a b true false) (dotAt g a b true true))
theorem one_ (g:Single) (a b:Bool):inner₁ g a b=if a=b then integer (2^k1 g) else zero:=by
  cases g <;>cases a <;>cases b <;>decide
theorem two_ (g:Double) (a b:Pair):inner₂ g a b=if a=b then integer (2^k2 g) else zero:=by
  rcases a with ⟨a,c⟩;rcases b with ⟨b,d⟩;cases g <;>cases a <;>cases b <;>cases c <;>cases d <;>decide
theorem num1 (g:Single) (a b:Bool):
    (∑y:Bool,star (value (single g y a))*value (single g y b))=if a=b then 2^(k1 g) else 0:=by
  have h:=congrArg value (one_ g a b);rw [inner₁,value_add,value_mul,value_mul,value_conj,value_conj] at h
  rw [Fintype.sum_bool];by_cases ne:a=b
  · rw [if_pos ne] at h ⊢;rw [val_int,Nat.cast_pow,Nat.cast_ofNat] at h;convert h using 1;ac_rfl
  · rw [if_neg ne] at h ⊢;convert h.trans value_zero using 1;ac_rfl
theorem num2 (g:Double) (a b:Pair):
    (∑y:Pair,star (value (pair g y a))*value (pair g y b))=if a=b then 2^(k2 g) else 0:=by
  have h:=congrArg value (two_ g a b);simp only [inner₂,dotAt,value_add,value_mul,value_conj] at h
  rw [Fintype.sum_prod_type];simp only [Fintype.sum_bool]
  by_cases ne:a=b
  · rw [if_pos ne] at h ⊢;rw [val_int,Nat.cast_pow,Nat.cast_ofNat] at h;convert h using 1;ac_rfl
  · rw [if_neg ne] at h ⊢;convert h.trans value_zero using 1;ac_rfl
theorem normalize {I:Type} [Fintype I] [DecidableEq I] (A:I→I→ℂ) (a b:I) (k:ℕ)
    (h:(∑y,star (A y a)*A y b)=if a=b then 2^k else 0):
    (∑y,star (A y a/scale^k)*(A y b/scale^k))=if a=b then 1 else 0:=by
  have each (y:I):star (A y a/scale^k)*(A y b/scale^k)=(star (A y a)*A y b)/((2:ℂ)^k):=by
    have s_:scale^k*star (scale^k)=((Complex.normSq (scale^k)):ℂ):=Complex.mul_conj _
    rw [star_div₀,div_mul_div_comm,mul_comm (star (scale^k)),s_,QuantumMarginal.den];norm_num
  simp_rw [each,div_eq_mul_inv];rw [←Finset.sum_mul,h];split <;>simp
theorem original1 (g:Single) (a b:Bool):(∑y:Bool,star (oneGate g y a)*oneGate g y b)=if a=b then 1 else 0:=by
  simpa only [single_value] using normalize (fun y a=>value (single g y a)) a b (k1 g) (num1 g a b)
theorem original2 (g:Double) (a b:Pair):(∑y:Pair,star (twoGate g y a)*twoGate g y b)=if a=b then 1 else 0:=by
  simpa only [pair_value] using normalize (fun y a=>value (pair g y a)) a b (k2 g) (num2 g a b)
#print axioms original1
#print axioms original2
end Paper7.QuantumIsometry

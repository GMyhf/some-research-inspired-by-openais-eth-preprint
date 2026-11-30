import Paper7.CircuitLanguageExactWidthCNFCodec
import Paper7.CircuitLanguageExactWidthEnumerateMemory
import Paper7.CircuitOracleCompactBitWidth

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
open Relativized WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactWords CompactMemory WitnessFields BitStream

def lowField (N size q : Term k):Field k:=⟨size,fun d=>(publicWord N q).bit d⟩
theorem low_value (N size q : Term k) (v : Fin k→ℕ) (m raw : ℤ→Bool) {b : ℕ}
    (H:Ready raw m (N.eval v) b) (qsmall:q.eval v≤bits (N.eval v)+1) (fit:size.eval v≤bits (N.eval v)+1):
    Fits (lowField N size q) v m (numeral (size.eval v) (q.eval v)):=by
  rw [numeral,NativeBinary.low_digits];refine ⟨List.length_ofFn.symm,?_⟩
  intro i hi
  have cap:i.eval v<size.eval v:=by simpa only [List.length_ofFn] using hi
  rw [List.getElem_ofFn];exact public_value H q i qsmall (by omega)

def widthDigit (N n j : Term k):Formula k:=.branch (n.minus (.constant 1)) (.constant 0) (.fixed false)
    (activeDigit N (n.minus (.constant 1)) j)
theorem width_digit (N n j : Term k) (v : Fin k→ℕ) (m raw : ℤ→Bool) {b : ℕ}
    (H:Ready raw m (N.eval v) b) (small:n.eval v≤bits (N.eval v)+1):
    (widthDigit N n j).value v m=true↔j.eval v<addressWidth (n.eval v):=by
  rw [widthDigit,UniformTableau.branch_value]
  change ((if (n.minus (.constant 1)).eval v=0 then false else (activeDigit N (n.minus (.constant 1)) j).value v m)=true)↔_
  by_cases zero:(n.minus (.constant 1)).eval v=0
  · rw [if_pos zero];change (false=true)↔j.eval v<Nat.clog 2 (n.eval v)
    rw [Nat.lt_clog_iff_pow_lt (by decide:1<2)]
    change n.eval v-1=0 at zero;have positive:=Nat.two_pow_pos (j.eval v);simp;omega
  · rw [if_neg zero,active_iff H _ _ zero (by change n.eval v-1≤_;omega)]
    change j.eval v<(n.eval v-1).log2+1↔j.eval v<Nat.clog 2 (n.eval v)
    change n.eval v-1≠0 at zero
    rw [Nat.lt_succ_iff,Nat.le_log2 zero,Nat.lt_clog_iff_pow_lt (by decide:1<2)]
    omega

def widthTest (N n b : Term k):Formula k:=Formula.binary (· && ·) (Formula.same false (widthDigit N n b))
  (.branch b (.constant 0) (.fixed true) (widthDigit N n (b.minus (.constant 1))))
theorem width_test (N n u : Term k) (v : Fin k→ℕ) (m raw : ℤ→Bool) {b : ℕ}
    (H:Ready raw m (N.eval v) b) (small:n.eval v≤bits (N.eval v)+1):
    (widthTest N n u).value v m=true↔u.eval v=addressWidth (n.eval v):=by
  have h:=width_digit N n u v m raw H small
  have p:=width_digit N n (u.minus (.constant 1)) v m raw H small
  rw [widthTest,Formula.binary_value,Bool.and_eq_true,Formula.same_value,decide_eq_true_eq,UniformTableau.branch_value]
  change ((widthDigit N n u).value v m=false ∧ (if u.eval v=0 then true else (widthDigit N n (u.minus (.constant 1))).value v m)=true)↔_
  change _↔u.eval v-1<_ at p
  cases a:(widthDigit N n u).value v m <;>cases b_:(widthDigit N n (u.minus (.constant 1))).value v m <;>
    by_cases zero:u.eval v=0 <;>simp_all <;>omega

def headField (N size n : Term k):=append (append (fill size true) (lit [false])) (lowField N size n)
theorem head_value (N s n : Term k) (v : Fin k→ℕ) (m raw : ℤ→Bool) {b : ℕ}
    (H:Ready raw m (N.eval v) b) (qsmall:n.eval v≤bits (N.eval v)+1) (fit:s.eval v≤bits (N.eval v)+1)
    (actual:s.eval v=addressWidth (n.eval v+1)):Fits (headField N s n) v m (head (n.eval v)):=by
  have both:=appended (appended (filled s true v m) (literal [false] v m)) (low_value N s n v m raw H qsmall fit)
  simpa only [headField,head,Fields.unary,actual] using both

end Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.width_test
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.head_value


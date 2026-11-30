import Paper7.FinitePrecisionHermiteWidth
import Paper7.NativeRadixProgram

/-! At a power-of-two argument, high monomials disappear modulo the
packed word. The physical balanced-radix circuit can therefore recover
only the required low coefficients, regardless of the higher degree. -/
noncomputable section
namespace Paper7.NativeHermiteMachine
open HermiteEmitter HermiteEmitter.Expr Polynomial FinitePrecision NativeComplexity.IntegerWeightCode
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter NativeBinary
open scoped BigOperators Polynomial

theorem low_packed (P:Expr) (k m:ℕ):
    let width:=(k+1)*m;let base:ℤ:=2^(k+1)
    ((P.scalar base:ℤ):Word width)=
      (evalDigits base ((List.range m).map P.poly.coeff):Word width):=by
  let b:ℤ:=2^(k+1);let p:=P.poly;let q:=NativeBasis.cut m p
  have h:(evalDigits b ((List.range m).map p.coeff))=q.eval b:=by
    rw [NativeSignedRadix.eval_range]
    apply Eq.trans _ (low_eval P m b)
    apply Finset.sum_congr rfl;intro i hi
    rw [get_lt _ (Finset.mem_range.mp hi),dense_spec P m ⟨i,Finset.mem_range.mp hi⟩]
  have diff:q.eval b=p.eval b-b^m*(p /ₘ X^m).eval b:=by
    change (p %ₘ X^m).eval b=_
    rw [modByMonic_eq_sub_mul_div _ (monic_X.pow _),eval_sub,eval_mul,eval_pow,eval_X]
  have vanish:((b^m:ℤ):Word ((k+1)*m))=0:=by
    have eq:b^m=((2^((k+1)*m):ℕ):ℤ):=by dsimp only [b];rw [pow_mul,Nat.cast_pow,Nat.cast_pow];norm_num
    rw [eq,Int.cast_natCast];exact ZMod.natCast_self _
  dsimp only;change ((P.scalar b:ℤ):Word ((k+1)*m))=(evalDigits b ((List.range m).map p.coeff):Word ((k+1)*m))
  rw [h,diff,Int.cast_sub,Int.cast_mul,vanish,zero_mul,sub_zero,scalar_spec]

theorem coefficient_small (x:Fin Q→ℤ) (n:Fin Q→ℕ) (i:Fin Q) (j:Fin (n i))
    (H b:ℕ) (bounded:∀t,n t≤H) (bitsIn:∀t,|x t|≤(2:ℤ)^b) (r:ℕ) (hr:r<n i):
    ((localExpr x n i j.val).poly.coeff r).natAbs<2^(heightExponent Q H b+1):=by
  let A:ℤ:=2^(b+H+2);let P:=localExpr x n i j.val
  have hA:2≤A:=by change (2:ℤ)^1≤2^(b+H+2);exact pow_le_pow_right₀ (by decide) (by omega)
  have low (t):|x t|≤A:=(bitsIn t).trans (pow_le_pow_right₀ (by decide) (by omega))
  have len:(n i:ℤ)≤A:=by
    have hh:H≤2^(b+H+2):=H.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    change (n i:ℤ)≤2^(b+H+2);exact_mod_cast (bounded i).trans hh
  have actual:=coefficient_bound hA P (local_bounded_atoms x n i hA low j.val) (n i) len ⟨r,hr⟩
  have count:P.nodes≤rowSize Q H:=local_size x n bounded i j
  have bound:A^P.nodes≤(2:ℤ)^(heightExponent Q H b):=by
    rw [heightExponent,pow_mul]
    exact pow_le_pow_right₀ (by omega:1≤A) (by omega)
  have height_:((P.poly.coeff r).natAbs:ℤ)≤(2:ℤ)^(heightExponent Q H b):=by
    rw [Int.natCast_natAbs];exact actual.trans bound
  have nat_:(P.poly.coeff r).natAbs≤2^(heightExponent Q H b):=by exact_mod_cast height_
  exact nat_.trans_lt (Nat.pow_lt_pow_right (by decide:1<2) (Nat.lt_succ_self _))

theorem unpacked (P:Expr) (k w count a d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (fit:a.eval v+(k.eval v+1)*count.eval v≤d.eval v)
    (small:∀j<count.eval v,(P.poly.coeff j).natAbs<2^k.eval v)
    (raw:view m (a.eval v) ((k.eval v+1)*count.eval v)=encode _ (P.scalar ((2:ℤ)^(k.eval v+1)):Word ((k.eval v+1)*count.eval v))):
    let out:=rows 0 m ((NativeSignedRadix.decodeProgram k w count a d).rows v)
    (∀j:ℕ,j<d.eval v→ out j=m j) ∧ ∀j,j<count.eval v→
      view out ((NativeSignedRadix.resultAt k count d).eval v+w.eval v*j) (w.eval v)=encode _ (P.poly.coeff j:Word (w.eval v)):=by
  apply NativeSignedRadix.decoded k w count a d v m P.poly.coeff small fit
  apply raw.trans;apply congrArg (encode _)
  have eq:=low_packed P (k.eval v) (count.eval v)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using eq

end Paper7.NativeHermiteMachine
#print axioms Paper7.NativeHermiteMachine.unpacked
#print axioms Paper7.NativeHermiteMachine.coefficient_small

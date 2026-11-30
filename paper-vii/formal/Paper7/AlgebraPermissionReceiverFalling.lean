import Paper7.AlgebraPermissionReceiverFeatures

/-! The full-box receiver family consists of actual staged functions, one
falling polynomial on a publicly selected residue class per column. Taking
the mixed difference on each nonempty class produces a nonzero diagonal. -/
namespace Paper7.ReceiverFalling
open Finset FinitePrecision ReceiverCells ReceiverFeatures
variable {I:Type} [Fintype I] [DecidableEq I] {side:I→ℕ} {u p:ℕ}

noncomputable def value (x:Box side) (m:Feature side u p):Word p:=
  if cell u x=m.1 then (MvPolynomial.eval (fun i=>((x i).val:ℤ)/2^u) (fallingPolynomial m.2.val):Word p) else 0

omit [Fintype I] [DecidableEq I] in
private theorem agrees (x:Box side) (v:I→Fin (2^u))
    (h:∀i,((x i).val:ℤ)≡((v i).val:ℤ) [ZMOD (2:ℤ)^u]) (r:Cell side u):
    cell u x=r ↔ ∀i,(v i).val=(r i).val:=by
  have hv (i:I):(x i).val%2^u=(v i).val:=by
    have eq_:((x i).val:ℤ)≡((v i).val:ℤ) [ZMOD ((2^u:ℕ):ℤ)]:=by simpa using h i
    have hh:=(Int.natCast_modEq_iff.mp eq_)
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt (v i).isLt] using hh
  constructor
  · intro e i
    exact (hv i).symm.trans (congrArg (fun z:Fin (min (side i) (2^u))=>z.val) (congrFun e i))
  · intro e;funext i;exact Fin.ext ((hv i).trans (e i))

theorem staged (L:List ℕ) (m:Feature side (depthOfSchedule L) p):Staged side L p (fun x=>value x m):=by
  classical
  apply staged_of_canonical
  intro v
  by_cases e:∀i,(v i).val=(m.1 i).val
  · refine ⟨fallingPolynomial m.2.val,?_⟩
    intro x hx;simp only [value,if_pos ((agrees x v hx m.1).mpr e)]
  · refine ⟨0,?_⟩
    intro x hx;simp [value,show cell (depthOfSchedule L) x≠m.1 from fun h=>e ((agrees x v hx m.1).mp h)]

noncomputable def weight (m:Feature side u p):Word p:=(factorialWeight m.2.val:ℕ)
omit [DecidableEq I] in
theorem visible (m:Feature side u p):weight m≠0:=fun h=>m.2.property ((ZMod.natCast_eq_zero_iff ..).mp h)

omit [DecidableEq I] in
theorem evaluated (r:Cell side u) (k:ClosedBox (last r)) (hk:retained p k) (z:ClosedBox (last r)):
    value (point r z) (Sigma.mk r ⟨k,hk⟩)=
      ((factorialWeight k:ℕ):Word p)*binomWeight p z k:=by
  have coords (i:I):((point r z i).val:ℤ)/2^u=((z i).val:ℤ):=by
    exact_mod_cast normalized r z i
  simp only [value,row,if_true,coords,eval_fallingPolynomial,Int.cast_mul,Int.cast_natCast,binomWeight,mul_comm]

theorem diagonal (m n:Feature side u p):
    column (near (fun x j=>value x j) m.1) m.2.val n=(if m=n then weight m else 0):=by
  classical
  rcases m with ⟨r,⟨k,hk⟩⟩;rcases n with ⟨s,⟨l,hl⟩⟩
  rw [column_formula,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,near]
  by_cases e:r=s
  · subst s
    simp only [evaluated]
    have diag:=congrArg (fun t:ℤ=>(t:Word p)) (mixedDifference_binomial l k)
    simp only [mixedDifference,Int.cast_sum,Int.cast_mul,apply_ite,Int.cast_one,Int.cast_zero] at diag
    calc
      _=(factorialWeight l:Word p)*∑i:ClosedBox (last r),signedWeight p k i*binomWeight p i l:=by
        rw [Finset.mul_sum];apply sum_congr rfl;intro z _;ring
      _=(factorialWeight l:Word p)*(if k=l then 1 else 0):=by
        congr 1
        by_cases q:k=l <;> simpa only [q,if_true,if_false,signedWeight,binomWeight] using diag
      _=_:=by by_cases q:k=l <;> simp_all [weight]
  · simp [value,row,e,show (Sigma.mk r ⟨k,hk⟩:Feature side u p)≠Sigma.mk s ⟨l,hl⟩ from fun eq_=>e (congrArg Sigma.fst eq_)]

#print axioms staged
#print axioms visible
#print axioms diagonal
end Paper7.ReceiverFalling

import Paper7.OrdinaryMenuMaskedCount

/-! Some supported input itself makes at least n additional requests.
Cutting away all unvisited long branches preserves short executions,
including data-dependent choices of address. -/
noncomputable section
namespace Paper7.OrdinaryMenuThreshold.Binary
variable {I:Type}
def reads : Binary I→(I→Bool)→ℕ
  | .done _,_=>0
  | .read i no yes,ask=>(if ask i then reads yes ask else reads no ask)+1
def cutoff : ℕ→Binary I→Binary I
  | _,.done v=>.done v
  | 0,.read _ _ _=>.done 0
  | n+1,.read i no yes=>.read i (cutoff n no) (cutoff n yes)
theorem cutoff_depth (d:ℕ) (t:Binary I):(cutoff d t).depth≤d:=by
  induction d generalizing t with
  | zero=>cases t <;>exact le_rfl
  | succ d ih=>
    cases t with
    | done _=>exact Nat.zero_le _
    | read i no yes=>exact Nat.add_le_add_right (max_le (ih no) (ih yes)) 1
theorem cutoff_value (d:ℕ) (t:Binary I) (ask:I→Bool) (fits:t.reads ask≤d):
    (cutoff d t).result ask=t.result ask:=by
  induction d generalizing t with
  | zero=>
    cases t with
    | done _=>rfl
    | read i no yes=>simp only [reads] at fits;omega
  | succ d ih=>
    cases t with
    | done _=>rfl
    | read i no yes=>
      cases h:ask i <;>simp only [reads,h,Bool.false_eq_true,if_false,if_true,Nat.add_le_add_iff_right] at fits
      · simpa only [cutoff,result,h,Bool.false_eq_true,if_false] using ih no fits
      · simpa only [cutoff,result,h,if_true] using ih yes fits

theorem supported_cost {n:ℕ} (t:Binary I) (reply:Fin (2^n)→I→Bool)
    (works:∀B,t.result (reply B)=B.val):∃B:Fin (2^n),n≤t.reads (reply B):=by
  by_cases empty:n=0
  · exact ⟨⟨0,Nat.two_pow_pos n⟩,by omega⟩
  by_contra! short
  have depth_:n≤(cutoff (n-1) t).depth:=by
    apply necessary _ reply
    intro B
    rw [cutoff_value _ _ _ (by have h:=short B;omega),works,each]
  have cap:=cutoff_depth (n-1) t
  omega
end Paper7.OrdinaryMenuThreshold.Binary

namespace Paper7.OrdinaryMenuThreshold.Masked
open SourceSeats OrdinaryMenuPermission HCSwitch PermanentEncoding
variable {P I:Type} (A:P→Type) [∀p,CommRing (A p)] (base:∀p,TruncatedProbeMenu.Base→+*A p)
attribute [local irreducible] menu thresholdBank thresholdValue commonFormula combinedBank combinedValue
section Threshold
variable {n:ℕ} (S:Named (OrdinaryMenuThreshold.fixed n))
local notation "T₀" => thresholdBank A S
include base in
theorem some_threshold (observe:Bank (OrdinaryMenuThreshold.fixed n) A→Binary I)
    (reply:Fin (2^n)→I→Bool)
    (correct:∀B:Fin (2^n),((observe (T₀ B)).result (reply B):ℤ)=thresholdValue S B):
    ∃B:Fin (2^n),n≤(observe (T₀ B)).reads (reply B):=by
  have exact_ (B:Fin (2^n)):(observe (fun _ _=>0)).result (reply B)=B.val:=by
    have eq_:=correct B
    rw [threshold_same A S base B,threshold_value] at eq_
    exact Int.ofNat_inj.mp eq_
  obtain ⟨B,more⟩:=Binary.supported_cost _ reply exact_
  exact ⟨B,by rw [threshold_same A S base B];exact more⟩
end Threshold
variable {n m K:ℕ} (root:Fin (OrdinaryMenuPermission.N m)) (rep:Edge (Full m)→Fin K)
  (S:Named (commonFormula (n:=n) (m:=m) (K:=K) root rep))
local notation "shape₀" => commonFormula (n:=n) (m:=m) (K:=K) root rep
local notation "T₁" => combinedBank (n:=n) (m:=m) (K:=K) A root rep S
include base in
theorem some_joint (observe:Bank shape₀ A→Binary I) (reply:Fin (2^n)→I→Bool)
    (correct:∀B:Fin (2^n),((observe (T₁ B (successor m))).result (reply B):ℤ)=
      combinedValue (n:=n) (m:=m) (K:=K) root rep S B (successor m)):
    ∃B:Fin (2^n),n≤(observe (T₁ B (successor m))).reads (reply B):=by
  have exact_ (B:Fin (2^n)):(observe (fun _ _=>0)).result (reply B)=B.val:=by
    have eq_:=correct B
    rw [combined_same (n:=n) (m:=m) (K:=K) A root rep S base B (successor m),combined_value] at eq_
    exact Int.ofNat_inj.mp eq_
  obtain ⟨B,more⟩:=Binary.supported_cost _ reply exact_
  exact ⟨B,by rw [combined_same (n:=n) (m:=m) (K:=K) A root rep S base B (successor m)];exact more⟩
end Paper7.OrdinaryMenuThreshold.Masked
#print axioms Paper7.OrdinaryMenuThreshold.Binary.supported_cost
#print axioms Paper7.OrdinaryMenuThreshold.Masked.some_threshold
#print axioms Paper7.OrdinaryMenuThreshold.Masked.some_joint

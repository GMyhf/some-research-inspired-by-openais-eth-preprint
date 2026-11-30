import SharpFixedNativeScalar

namespace SharpETH.Fixed.ConcreteNative
noncomputable section
open Paper7 NativeDfsActive NativeDfsLeaf FinitePrecision
open Concrete Incidence NativeIncidence
open scoped BigOperators Classical

def accepted (q : NativeIncidence.Input (L:=L) (R:=R) (n:=n)) (kind : Fin L → RowKind)
    (a : Fin (edges q) → Bool) : Prop :=
  (∀ v : Fin (L+n), localPred (R:=R) (n:=n) kind (Fin.castAdd (R+n) v)
    (localWord (leftEnd q) v a) = true) ∧
  (∀ v : Fin (R+n), localPred (R:=R) (n:=n) kind (Fin.natAdd (L+n) v)
    (localWord (rightEnd q) v a) = true)

theorem prod_scalar_indicator {I : Type} [Fintype I] (bs : I→Bool) (p : ℕ) :
    (∏ i, (wordScalar (p:=p) (bs i))) = if ∀ i, bs i=true then 1 else 0 := by
  classical
  by_cases hg : ∀ i, bs i=true
  · simp [hg,wordScalar]
  · rw [if_neg hg]
    push_neg at hg
    obtain ⟨j,hj⟩ := hg
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [wordScalar,hj]

theorem contraction_indicator {p : ℕ} (T : NativeNetwork.Net (Word p))
    (P : (T.E→Bool)→Prop)
    (he : ∀ a, (∏ i,T.lval i a)*(∏ i,T.rval i a) = if P a then 1 else 0) :
    NativeNetwork.contraction T = (Nat.card {a // P a} : Word p) := by
  unfold NativeNetwork.contraction
  simp only [he]
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  let s := (Finset.univ : Finset (T.E→Bool)).filter P
  let equiv : {a // a∈s} ≃ {a // P a} :=
    ⟨fun a=>⟨a.val,(Finset.mem_filter.mp a.property).2⟩,
      fun a=>⟨a.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩⟩,
      fun _=>rfl,fun _=>rfl⟩
  have h : s.card = Nat.card {a // P a} := by
    rw [←Fintype.card_coe s,←Nat.card_eq_fintype_card]
    exact Nat.card_congr equiv
  exact congrArg (fun i : ℕ => (i:Word p)) h

set_option maxHeartbeats 1800000 in
theorem actual_scalar_card (q : NativeIncidence.Input (L:=L) (R:=R) (n:=n)) (kind : Fin L→RowKind) :
    NativeNetwork.contraction (scalarNetwork q kind) =
      (Nat.card {a : Fin (edges q)→Bool // accepted q kind a} : Word (n+1)) := by
  classical
  have one (a : Fin (edges q)→Bool) :
      (∏ i : Fin (L+n), (scalarNetwork q kind).lval i a) *
        (∏ i : Fin (R+n), (scalarNetwork q kind).rval i a) =
        if accepted q kind a then (1:Word (n+1)) else 0 := by
    have eqL (i : Fin (L+n)) : (scalarNetwork q kind).lval i a =
        wordScalar (localPred (R:=R) (n:=n) kind (Fin.castAdd (R+n) i)
          (localWord (leftEnd q) i a)) := by
      unfold scalarNetwork
      change wordScalar (localPred kind _ (Paper7.NativeDfsLeaf.portTable _ _ _))=_
      rw [port_table]
      rfl
    have eqR (i : Fin (R+n)) : (scalarNetwork q kind).rval i a =
        wordScalar (localPred (R:=R) (n:=n) kind (Fin.natAdd (L+n) i)
          (localWord (rightEnd q) i a)) := by
      unfold scalarNetwork
      change wordScalar (localPred kind _ (Paper7.NativeDfsLeaf.portTable _ _ _))=_
      rw [port_table]
      rfl
    simp only [eqL,eqR,prod_scalar_indicator]
    unfold accepted
    split <;> split <;> simp_all
  exact contraction_indicator (scalarNetwork q kind) (accepted q kind) one

#print axioms prod_scalar_indicator
#print axioms actual_scalar_card
end
end SharpETH.Fixed.ConcreteNative







import Paper7.NormalBarrierStatePath
import Paper7.NormalBarrierFieldKernel
import Paper7.NormalBarrierFingerprint

/-! Exact counting of the uniformly sampled binary linear readout and
of the complete two-stage singleton-or-many witness experiment. -/

noncomputable section
namespace Paper7.NormalBarrier.StatePath
open scoped BigOperators
open Module Fingerprint
variable {K:Type*} [Field K] [Algebra Bit K] {e:ℕ}

def dual (B:Basis (Fin e) Bit K) (v:Fin e→Bit) : K→ₗ[Bit]Bit := B.constr Bit v

def dualAt (B:Basis (Fin e) Bit K) (x:K) : (Fin e→Bit)→+Bit where
  toFun := fun v => dual B v x
  map_zero' := by simp [dual]
  map_add' v v' := by simp [dual]

theorem dual_surjective (B:Basis (Fin e) Bit K) {x:K} (nz:x≠0) : Function.Surjective (dualAt B x) := by
  have some : ∃j,B.repr x j≠0 := by
    by_contra! no
    apply nz
    apply B.repr.injective
    ext j; simp [no]
  obtain ⟨j,nonzero⟩ := some
  have one : B.repr x j=1 := by
    generalize eq:B.repr x j=v at nonzero ⊢
    fin_cases v
    · exact False.elim (nonzero rfl)
    · rfl
  intro y
  refine ⟨fun i => if i=j then y else 0,?_⟩
  change B.constr Bit (fun i => if i=j then y else 0) x=y
  rw [Basis.constr_apply_fintype,Finset.sum_eq_single j]
  · simp [Basis.equivFun_apply,one]
  · intro i _ ne; simp [ne]
  · simp

def detected (B:Basis (Fin e) Bit K) (x:K) := Finset.univ.filter (fun q:Fin e→Bit => dual B q x≠0)

theorem half_duals (B:Basis (Fin e) Bit K) {x:K} (nz:x≠0) : 2*(detected B x).card=2^e := by
  classical
  let f := dualAt B x
  let miss := Finset.univ.filter (fun q:Fin e→Bit => f q=0)
  have size : Nat.card f.ker=miss.card := by
    calc
      Nat.card f.ker=Nat.card miss := Nat.card_congr (Equiv.subtypeEquivRight (fun q => by simp [miss]))
      _ = _ := by simp [Nat.card_eq_fintype_card]
  have range : f.range=⊤ := AddMonoidHom.range_eq_top.mpr (dual_surjective B nz)
  have prod := f.ker.card_mul_index
  rw [AddSubgroup.index_ker,range,size] at prod
  simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,ZMod.card] at prod
  have bal := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ:Finset (Fin e→Bit))) (fun q => f q=0)
  change miss.card+(detected B x).card=Finset.univ.card at bal
  simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card] at bal
  have top : Nat.card (⊤:AddSubgroup Bit)=2 := by
    rw [Nat.card_congr (AddSubgroup.topEquiv (G := Bit)).toEquiv]
    simp [Nat.card_eq_fintype_card]
  rw [Nat.card_eq_fintype_card] at top
  rw [top] at prod
  omega

end Paper7.NormalBarrier.StatePath

#print axioms Paper7.NormalBarrier.StatePath.half_duals

import Paper7.FourCloneMomentAddress
import Paper7.NativeDfsOriginalMenu

/-! The constructed singleton and baseline are members of the printed
screened menu. Reading their original finite weight list gives exactly
the exponent functions used at the native child, with explicit degree
and weight rather than an assumed mode-admissibility certificate. -/
noncomputable section
namespace Paper7.FourCloneMoment.Mode
open NativeDfsBudget.Original ModeLabels SelectedRows SelectedPacket NativePacketSum SelectedRecurrence
open scoped BigOperators
variable {B r d n:ℕ} (s:Symbols B r)
def designated (p:Fin B) (u:Tile d) (b:Fin n) (apart:src s p u≠dst s p u):Target s p (dst s p u) d n:=(⟨u,apart,rfl⟩,b)
theorem at_target (p:Fin B) (u:Tile d) (b:Fin n) (apart:src s p u≠dst s p u):
    singleton s p u b p (dst s p u)=Finsupp.single (designated s p u b apart) 1:=by
  ext v
  have same:v.1.val=u ∧ v.2=b ↔ designated s p u b apart=v:=by
    constructor
    · rintro ⟨h,j⟩;exact Prod.ext (Subtype.ext h.symm) j.symm
    · rintro rfl;exact ⟨rfl,rfl⟩
  simp [singleton,Finsupp.single_apply,same]
theorem different_target (p:Fin B) (u:Tile d) (b:Fin n) (k:Fin B) (g:Fin r) (apart:k≠p ∨ g≠dst s p u):
    singleton s p u b k g=0:=by
  ext v
  have no:¬(k=p ∧ v.1.val=u ∧ v.2=b):=by
    rintro ⟨rfl,at_,_⟩
    have actual:(dst s k u)=g:=at_ ▸ v.1.property.2
    exact apart.elim (fun h=>h rfl) (fun h=>h actual.symm)
  simp [singleton,no]
theorem mass (p:Fin B) (u:Tile d) (b:Fin n) (apart:src s p u≠dst s p u):
    actualDegree s (singleton s p u b)=1 ∧ weight s (singleton s p u b)=b.val+1:=by
  let q:=dst s p u
  constructor
  · rw [actualDegree,Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q,at_target s p u b apart]
      · simp
      · intro g _ ne;rw [different_target s p u b p g (Or.inr ne)];simp
      · simp
    · intro j _ ne;apply Finset.sum_eq_zero;intro g _
      rw [different_target s p u b j g (Or.inl ne)];simp
    · simp
  · rw [weight,Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single p];unfold localWeight
      · rw [at_target s p u b apart];simp [ModeChoices.weight,Finsupp.single_apply,designated]
      · intro j _ ne;rw [localWeight,different_target s p u b j q (Or.inl ne)];simp [ModeChoices.weight]
      · simp
    · intro g _ ne;apply Finset.sum_eq_zero;intro j _
      rw [localWeight,different_target s p u b j g (Or.inr ne)];simp [ModeChoices.weight]
    · simp
def issued (A:Address s d n) (m:ℕ) (deg:actualDegree s A≤m) (cost:weight s A≤n):Screened s d n m:=
  write s ⟨give s A deg,by rw [pick_degree,←actual_sum];exact deg,Nat.lt_succ_of_le cost⟩
theorem read_issued (A:Address s d n) (m:ℕ) (deg:actualDegree s A≤m) (cost:weight s A≤n):
    address s (issued s A m deg cost).val=A:=by
  ext p g v
  let c:NativeModeCount.Color s d:=⟨g,p,v.1⟩
  change valueAt (toList s _) (p,v.1.val) v.2=A p g v
  exact (actual_at s _ _ _).trans (at_color s A c v.2)
theorem legal (p:Fin B) (u:Tile d) (b:Fin n) (apart:src s p u≠dst s p u) (m:ℕ) (room:0<m):
    (∃v:Screened s d n m,address s v.val=singleton s p u b) ∧ ∃v:Screened s d n m,address s v.val=baseline s:=by
  have h:=mass s p u b apart
  have d_:actualDegree s (singleton s p u b)≤m:=h.1.le.trans room
  have w_:weight s (singleton s p u b)≤n:=h.2.le.trans b.isLt
  have db:actualDegree s (baseline (n:=n) (d:=d) s)≤m:=by simp [actualDegree,baseline]
  have wb:weight s (baseline (n:=n) (d:=d) s)≤n:=by simp [weight,localWeight,ModeChoices.weight,baseline]
  exact ⟨⟨_,read_issued s _ m d_ w_⟩,_,read_issued s _ m db wb⟩
end Paper7.FourCloneMoment.Mode
#print axioms Paper7.FourCloneMoment.Mode.legal

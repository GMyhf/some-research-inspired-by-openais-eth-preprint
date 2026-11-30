import Paper7.NormalBarrierRecordPhysical
import Paper7.NormalBarrierSelectionEntropy

/-! At every full owner cut, the useful natural boundary labels form
a globally faithful rectangular context. Its two list lengths are
dominated pointwise by the actual ring nonzeros on the same geometry. -/

noncomputable section
namespace Paper7.NormalBarrier.OwnerCut
open scoped BigOperators
open DNNF Crossing Records
attribute [local instance] Classical.propDecidable
variable {E V I:Type} [Fintype E] [Fintype V] [Fintype I] [DecidableEq E] [DecidableEq V] [DecidableEq I]
variable (G:Geometry E V I) (c:V→Bool) (Q:E→Type) [∀e,Fintype (Q e)] {H:Graph I}

def west {R:Type} [CommSemiring R] (F:Table G Q R) (j:Fin (width G c Q)) (x:originals G c→Bool) :=
  westSum G c Q F x (label G c Q j)
def east {R:Type} [CommSemiring R] (F:Table G Q R) (j:Fin (width G c Q)) (y:↥((originals G c)ᶜ:Finset I)→Bool) :=
  eastSum G c Q F y (label G c Q j)

variable (L:Table G Q ℕ) (ok:∀z,contract G Q L z=if H.pos z then 1 else 0)

include ok in
theorem paired_natural (x:originals G c→Bool) (y:↥((originals G c)ᶜ:Finset I)→Bool) :
    ∑j,west G c Q L j x*east G c Q L j y=if H.pos ((parts (originals G c)).symm (x,y)) then 1 else 0 := by
  let S:=originals G c
  let z: I→Bool:=(parts S).symm (x,y)
  have eq := (physical_sum G c Q L z).trans (ok z)
  have same:(parts S z)=(x,y):=(parts S).apply_symm_apply _
  change (∑j,west G c Q L j (parts S z).1*east G c Q L j (parts S z).2)=_ at eq
  rw [same] at eq
  exact eq

include ok in
theorem paired_small (x:originals G c→Bool) (y:↥((originals G c)ᶜ:Finset I)→Bool) :
    ∑j,west G c Q L j x*east G c Q L j y≤1 := by
  rw [paired_natural G c Q L ok]; split <;> decide

def naturalContext : Context H where
  side:=originals G c
  records:=width G c Q
  left:=leftUse (west G c Q L) (east G c Q L)
  right:=rightUse (west G c Q L) (east G c Q L)
  domL:=fun _=>True
  domR:=fun _=>True
  faithful z _:=by
    let x:=(parts (originals G c) z).1
    let y:=(parts (originals G c) z).2
    have eq:(∑j,west G c Q L j x*east G c Q L j y)=if H.pos z then 1 else 0 := (physical_sum G c Q L z).trans (ok z)
    have pos : 0<(∑j,west G c Q L j x*east G c Q L j y)↔∃j,0<west G c Q L j x ∧ 0<east G c Q L j y := by
      simp [Nat.pos_iff_ne_zero,Finset.sum_eq_zero_iff,not_or]
    constructor
    · intro yes; rw [if_pos yes] at eq
      obtain ⟨j,l,r⟩:=pos.mp (by omega)
      have u:useful (west G c Q L) (east G c Q L) j:=⟨⟨x,l⟩,y,r⟩
      exact ⟨j,⟨u,l⟩,u,r⟩
    · rintro ⟨j,l,r⟩
      have positive:=pos.mpr ⟨j,l.2,r.2⟩
      by_contra no; rw [if_neg no] at eq; omega

theorem active_le {U J:Type} [Fintype J] (A B:J→U→Prop) (u:U) (inc:∀j,A j u→B j u) : active A u≤active B u :=
  Finset.card_le_card (Finset.monotone_filter_right _ (fun j h=>inc j h))

variable {R:Type} [CommRing R] (φ:R→+*ZMod 2) (F:Table G Q R) (lift:∀v x e,φ (F v x e)=(L v x e:ZMod 2))

include lift in
theorem actual_low (z:I→Bool) (t:ℝ)
    (leftBound:(active (fun j x=>west G c Q F j x≠0) ((parts (originals G c) z).1):ℝ)≤t)
    (rightBound:(active (fun j y=>east G c Q F j y≠0) ((parts (originals G c) z).2):ℝ)≤t) :
    (naturalContext G c Q L ok).low t z := by
  have l (j) (x) : φ (west G c Q F j x)=((west G c Q L j x:ℕ):ZMod 2) := by
    simp only [west,westSum,westProduct,map_sum,map_prod,Nat.cast_sum,Nat.cast_prod]
    exact Finset.sum_congr rfl (fun _ _=>Finset.prod_congr rfl (fun _ _=>lift _ _ _))
  have r (j) (x) : φ (east G c Q F j x)=((east G c Q L j x:ℕ):ZMod 2) := by
    simp only [east,eastSum,eastProduct,map_sum,map_prod,Nat.cast_sum,Nat.cast_prod]
    exact Finset.sum_congr rfl (fun _ _=>Finset.prod_congr rfl (fun _ _=>lift _ _ _))
  refine ⟨⟨trivial,trivial⟩,le_trans ?_ leftBound,le_trans ?_ rightBound⟩
  · apply Nat.cast_le.mpr
    apply active_le (leftUse (west G c Q L) (east G c Q L)) _ _
    intro j use
    exact persistent φ _ _ (l j _) ((useful_one _ _ (paired_small G c Q L ok) j).1 _ use)
  · apply Nat.cast_le.mpr
    apply active_le (rightUse (west G c Q L) (east G c Q L)) _ _
    intro j use
    exact persistent φ _ _ (r j _) ((useful_one _ _ (paired_small G c Q L ok) j).2 _ use)

end Paper7.NormalBarrier.OwnerCut

#print axioms Paper7.NormalBarrier.OwnerCut.actual_low

import Paper7.NormalBarrierUsefulRecords

/-! Actual marginal records of a two-ended network. The matching
test inputs have all untouched variables pinned good. A useful unit
natural partial contraction forces a nonzero original ring record
whenever each original local tensor has the indicated low bit. -/

noncomputable section
namespace Paper7.NormalBarrier.OwnerCut
open scoped BigOperators
open DNNF Crossing Records
attribute [local instance] Classical.propDecidable

variable {E V I:Type} [Fintype E] [Fintype V] [Fintype I] [DecidableEq E] [DecidableEq V] [DecidableEq I]
variable (G:Geometry E V I) (c:V→Bool) (Q:E→Type) [∀e,Fintype (Q e)] {H:Graph I}
    (M:Matching H (originals G c))

def leftRecord {R:Type*} [CommSemiring R] (F:Table G Q R) (j:Fin (width G c Q)) (x:M.edges→Bool) :=
  westSum G c Q F (mleft M x) (label G c Q j)

def rightRecord {R:Type*} [CommSemiring R] (F:Table G Q R) (j:Fin (width G c Q)) (y:M.edges→Bool) :=
  eastSum G c Q F (mright M y) (label G c Q j)

theorem natural_box (F:Table G Q ℕ) (ok:∀z,contract G Q F z=if H.pos z then 1 else 0) (x y:M.edges→Bool) :
    ∑j,leftRecord G c Q M F j x*rightRecord G c Q M F j y=if good x y then 1 else 0 := by
  have l : (fun a:originals G c => M.box x y true a.val)=mleft M x := by funext i; simp [mleft,Matching.box,mix,i.property]
  have r : (fun a:↥((originals G c)ᶜ:Finset I) => M.box x y true a.val)=mright M y := by funext i; simp [mright,Matching.box,mix,Finset.mem_compl.mp i.property]
  have eq := (physical_sum G c Q F (M.box x y true)).trans (ok _)
  rw [l,r,M.cover_box x y] at eq
  exact eq

def mapped {R S:Type*} [CommSemiring R] [CommSemiring S] (φ:R→+*S) (F:Table G Q R) : Table G Q S :=
  fun v x e => φ (F v x e)

omit [DecidableEq V] in
theorem left_map {R S:Type*} [CommSemiring R] [CommSemiring S] (φ:R→+*S) (F:Table G Q R) (j) (x) :
    φ (leftRecord G c Q M F j x)=leftRecord G c Q M (mapped G Q φ F) j x := by
  simp only [leftRecord,westSum,westProduct,map_sum,map_prod,mapped]

theorem right_map {R S:Type*} [CommSemiring R] [CommSemiring S] (φ:R→+*S) (F:Table G Q R) (j) (y) :
    φ (rightRecord G c Q M F j y)=rightRecord G c Q M (mapped G Q φ F) j y := by
  simp only [rightRecord,eastSum,eastProduct,map_sum,map_prod,mapped]

theorem list_enlarge {U J:Type} [Fintype U] [Fintype J] (w:U→ℝ) (w0:∀x,0≤w x) (P S:J→U→Prop)
    (h:∀j x,P j x→S j x) : (∑x,w x*(active P x:ℝ))≤∑x,w x*(active S x:ℝ) := by
  simp only [←marginal]
  exact Finset.sum_le_sum (fun j _ => mass_mono w0 (h j))

theorem ring_lists {R:Type} [CommRing R] (φ:R→+*ZMod 2) (F:Table G Q R) (L:Table G Q ℕ)
    (lift:∀v x e,φ (F v x e)=(L v x e:ZMod 2)) (ok:∀z,contract G Q L z=if H.pos z then 1 else 0) :
    (4/3:ℝ)^M.edges.card≤
      (∑x,mu (1/3) x*(active (fun j x => leftRecord G c Q M F j x≠0) x:ℝ))*
      (∑y,mu (1/3) y*(active (fun j y => rightRecord G c Q M F j y≠0) y:ℝ)) := by
  let l := leftRecord G c Q M L
  let r := rightRecord G c Q M L
  have eq := natural_box G c Q M L ok
  have small (x y:M.edges→Bool) : ∑j,l j x*r j y≤1 := by rw [eq]; split <;> decide
  have maps : mapped G Q φ F=mapped G Q (Nat.castRingHom (ZMod 2)) L := funext (fun v => funext (fun x => funext (lift v x)))
  have ν0 (x:M.edges→Bool) : 0≤mu (1/3) x := mu_nonneg (by norm_num) (by norm_num) x
  have leL := list_enlarge _ ν0 (leftUse l r) (fun j x => leftRecord G c Q M F j x≠0) (by
    intro j x use
    apply persistent φ _ (l j x) _ ((useful_one l r small j).1 x use)
    rw [left_map,maps,←left_map]; rfl)
  have leR := list_enlarge _ ν0 (rightUse l r) (fun j y => rightRecord G c Q M F j y≠0) (by
    intro j y use
    apply persistent φ _ (r j y) _ ((useful_one l r small j).2 y use)
    rw [right_map,maps,←right_map]; rfl)
  have lower := unique_lists l r eq
  rw [Fintype.card_coe] at lower
  exact lower.trans (mul_le_mul leL leR (Finset.sum_nonneg (fun x _ => mul_nonneg (ν0 x) (Nat.cast_nonneg _)))
    (Finset.sum_nonneg (fun x _ => mul_nonneg (ν0 x) (Nat.cast_nonneg _))))

end Paper7.NormalBarrier.OwnerCut

#print axioms Paper7.NormalBarrier.OwnerCut.natural_box
#print axioms Paper7.NormalBarrier.OwnerCut.ring_lists

import Paper7.FourCloneMomentFocus
import Paper7.FourCloneMomentFullLaw

/-! Total-load and matching-load potentials on the same tape.
Every cell of the certified matching population has mean exactly a
sixth of the total mean. -/
noncomputable section
namespace Paper7.FourCloneMoment.Label
open CNF LocalLaw MainAverage
open scoped Classical BigOperators
variable {V K:Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (G:Finset (V×V)) (key:V→K) (regular:∀v,GraphCutMoments.degree G v=3)
def markedDeps (u:V×Fin 4):Finset (V×Fin 4):=
  Finset.univ.filter (fun v=>selected G v∈neighbors G key regular (selected G u))
omit [Fintype K] in
theorem marked_count (pairs:twoPins key) (u:V×Fin 4):(markedDeps G key regular u).card≤432:=by
  let s:=markedDeps G key regular u
  have unique:Function.Injective (selected G):=fun _ _ eq_=>(matching G regular).1 (congrArg Prod.fst eq_)
  have sub:s.image (selected G)⊆neighbors G key regular (selected G u):=by
    intro e hit;rcases Finset.mem_image.mp hit with ⟨v,hv,rfl⟩;exact (Finset.mem_filter.mp hv).2
  calc _=(s.image (selected G)).card:=(Finset.card_image_of_injective _ unique).symm
       _≤_:= (Finset.card_le_card sub).trans (neighbor_count G key regular pairs _)
def objective {k:ℕ} (x:Key G K→Tape k):ℚ:=
  energy (wire G key regular x)+energy (fun u:V×Fin 4=>wire G key regular x (selected G u))
theorem expected (k:ℕ) (pairs:twoPins key):
    mean (fun x:Key G K→Tape k=>objective G key regular x)≤504*(Fintype.card (Wire G):ℚ):=by
  let f:=fun (x:Key G K→Tape k) (e:Wire G)=>wire G key regular x e
  let m:=fun (x:Key G K→Tape k) (u:V×Fin 4)=>f x (selected G u)
  have all_:=Collision.energy_ f (neighbors G key regular) 432 (neighbor_count G key regular pairs)
    (population G key regular) (fun e v out=>wire_collision f _ (wire_sees G key regular) e v (separate G key regular e v out))
  have mark_:=Collision.energy_ m (markedDeps G key regular) 432 (marked_count G key regular pairs)
    (matching_population G key regular) (fun u v out=>wire_collision m (fun u=>atWire G key regular (selected G u))
      (fun u=>wire_sees G key regular (selected G u)) u v
      (separate G key regular _ _ (fun yes=>out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩))))
  change mean (fun x=>energy (f x)+energy (m x))≤_
  rw [mean_add]
  apply (add_le_add all_ mark_).trans
  rw [CNF.wire_count G regular,CNF.matching_size];push_cast;ring_nf;exact le_rfl
end Paper7.FourCloneMoment.Label
#print axioms Paper7.FourCloneMoment.Label.expected

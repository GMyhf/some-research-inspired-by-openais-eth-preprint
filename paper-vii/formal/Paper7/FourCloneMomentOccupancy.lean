import Paper7.FourCloneMomentCertify
import Paper7.NativeGraphPacketDensity
import Paper7.FourCloneMomentGraphLabels

/-! The rational counts in the covariance argument are exactly the
numbers of original wires emitted by the stable physical cell lists,
including the matching prefix. The identity uses the input's supplied
public equivalence between wire numbers and CNF incidences. -/
noncomputable section
namespace Paper7.FourCloneMoment.Label
open CNF MainAverage NativePhysicalSlots NativePhysicalSlots.Packing SourceSeats
open scoped Classical BigOperators
variable {V K:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (key:V→K)
variable (regular:∀v,GraphCutMoments.degree G v=3) {m k:ℕ} (id:Fin m≃Wire G) (x:Key G K→Tape k)
def physicalTag:=fun i:Fin m=>wire G key regular x (id i)
theorem exact_load (c:Class (k+1)):mass (wire G key regular x) c=(load (physicalTag G key regular id x) c:ℚ):=by
  let tag:=physicalTag G key regular id x
  let e: {i:Fin m//tag i=c}≃{i:Wire G//wire G key regular x i=c}:=Equiv.subtypeEquiv id (fun _=>Iff.rfl)
  rw [mass_card,←Fintype.card_congr e,Fintype.card_congr (fiber tag c),Fintype.card_fin]
def maskSeats {m:ℕ} (f:Fin m→Bool):{i:Fin m//f i=true}≃Fin (slots f).length where
  toFun i:=ordinal f i.val i.property
  invFun z:=⟨physical f z,occupied f z⟩
  left_inv _:=Subtype.ext (occupied_ordinal ..)
  right_inv _:=ordinal_occupied .. 
theorem exact_prefix (c:Class (k+1)):
    mass (fun u:V×Fin 4=>wire G key regular x (selected G u)) c=
    (Seats.firstCount (physicalTag G key regular id x) c (mark G id):ℚ):=by
  let tag:=physicalTag G key regular id x;let f:=Seats.mask tag c (mark G id) true
  let U:={u:V×Fin 4//wire G key regular x (selected G u)=c}
  let S:={i:Fin m//f i=true}
  let embed:U→S:=fun u=>⟨id.symm (selected G u.val),by
    apply decide_eq_true;constructor
    · change wire G key regular x (id (id.symm (selected G u.val)))=c;rw [Equiv.apply_symm_apply];exact u.property
    · exact decide_eq_true ⟨u.val,id.apply_symm_apply _⟩⟩
  have inject:Function.Injective embed:=by
    intro u v h;apply Subtype.ext;apply (matching G regular).1
    exact congrArg Prod.fst (id.symm.injective (congrArg Subtype.val h))
  have surj:Function.Surjective embed:=by
    intro i;have hit:tag i.val=c ∧ mark G id i.val=true:=of_decide_eq_true i.property
    obtain ⟨u,hu⟩:(∃u,id i.val=selected G u):=of_decide_eq_true hit.2
    refine ⟨⟨u,?_⟩,?_⟩
    · exact (congrArg (wire G key regular x) hu).symm.trans hit.1
    · apply Subtype.ext;change id.symm (selected G u)=i.val;rw [←hu,Equiv.symm_apply_apply]
  rw [mass_card,Fintype.card_congr (Equiv.ofBijective embed ⟨inject,surj⟩),Fintype.card_congr (maskSeats f),Fintype.card_fin];rfl
end Paper7.FourCloneMoment.Label
#print axioms Paper7.FourCloneMoment.Label.exact_load
#print axioms Paper7.FourCloneMoment.Label.exact_prefix

import Paper7.AlgebraPermissionRepairSwitch
import Paper7.AlgebraCycleCompletion

/-! Relabel the actual original CNF models by their spanning permutations
for any availability predicate, including predicates allowing loops that
a spanning permutation on at least two vertices never takes. -/
namespace Paper7.PermissionCoreModels

open Finset Equiv CycleCompletion CopyCuts
open scoped Classical

variable {N K:ℕ} (root:Fin N) (bits:Port N K→Bool) (H:Fin N→Fin N→Prop)

abbrev Models:=OrdinaryPermissions.model (HCPermissions.immutable (HCSwitch.loopless N) root
  (OrdinaryPermissions.bits (fun _=>true) (fun e j=>bits (e,j))))

noncomputable def equivalence (large:2≤N) (values:∀e:Edge N,(∀j,bits (e,j)=true)↔H e.val.1 e.val.2) :
    Models root bits≃{f:Spanning (Fin N) // ∀x,H x (f.val x)} := by
  let P(u w:Fin N):=u≠w ∧ H u w
  let D:=HCSwitch.loopless N
  have fit (u v:Fin N) (h:P u v):D u v=true:=decide_eq_true h.1
  let actual:={f:Perm (Fin N) // (∀x,P x (f x)) ∧ f.IsCycleOn Set.univ}
  letI : Nontrivial (Fin N):=Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
  let eq:actual≃{f:Spanning (Fin N) // ∀x,H x (f.val x)}:=
    {toFun:=fun f=>⟨⟨f.val,f.property.2⟩,fun x=>(f.property.1 x).2⟩
     invFun:=fun f=>⟨f.val.val,fun x=>⟨fun e=>f.val.property.apply_ne Set.nontrivial_univ (Set.mem_univ x) e.symm,f.property x⟩,f.val.property⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  let old:=(HCPermissions.model_fixed D root (fun _=>true) (fun e j=>bits (e,j))).trans
    (HCPermissions.availability D root (fun e j=>bits (e,j)))
  let select_:=HCSwitch.filtered D P fit
  have entry(e:Edge N):(∀j,bits (e,j)=true)↔@decide (P e.val.1 e.val.2) (Classical.propDecidable _)=true:=by
    constructor
    · intro h;exact @decide_eq_true _ (Classical.propDecidable _) ⟨of_decide_eq_true e.property,(values e).mp h⟩
    · intro h;exact (values e).mpr ((@of_decide_eq_true _ (Classical.propDecidable _) h).2)
  have reduce(z:HamiltonianWitness.CycleSet (PermanentEncoding.src D) (PermanentEncoding.dst D)):
      (∀e,z.val.val e=true→∀j,bits (e,j)=true)↔(∀e,z.val.val e=true→@decide (P e.val.1 e.val.2) (Classical.propDecidable _)=true):=
    forall_congr' (fun e=>forall_congr' (fun _=>entry e))
  exact old.trans ((Equiv.subtypeEquivRight reduce).trans (select_.trans eq))

theorem count (large:2≤N) (values:∀e:Edge N,(∀j,bits (e,j)=true)↔H e.val.1 e.val.2) :
    countCNF root bits=Nat.card {f:Spanning (Fin N) // ∀x,H x (f.val x)} :=
  (Nat.card_eq_fintype_card (α:=Models root bits)).symm.trans (Nat.card_congr (equivalence root bits H large values))

#print axioms count
end Paper7.PermissionCoreModels

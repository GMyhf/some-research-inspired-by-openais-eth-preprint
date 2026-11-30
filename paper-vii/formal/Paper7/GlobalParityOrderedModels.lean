import Paper7.GlobalParitySignedHost
import Paper7.GlobalParityOrderedDegrees
import Paper7.PermissionFixedEmptyPath

/-! Models, degrees and the declared input budget for the exact final
numbered file. Every pre-clone root and every permission name occurs;
no unprinted declaration contributes an extra factor of two. -/
noncomputable section
namespace Paper7.GlobalParityOrderedModels
open DefinitionalCNF OrdinaryPermissions CNFCloning OccurrenceCycle PermissionDiagonalOrder
open GlobalParityChronologicalNames GlobalParityOrderedDegrees GlobalParityFinalIncidences
open GlobalParityPublicArcNames GlobalParityPermissionNumbers PermanentEncoding HCSwitch
open scoped Classical
variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V)
def models_ (used:∀v,0<count F v):model (indexed F)≃model F:=
  (PermissionFixedEmptyPath.renamed (graph_ F) (secondIds F)).trans
    ((Equiv.subtypeEquivRight (fun y=>GlobalParityOrderedOccurrence.pointwise F (secondOrder F) (GlobalParitySecondTargets.signs F) y)).trans
      (OccurrenceCycle.modelEquiv F used))
theorem small (v:Fin (total F)):Fintype.card (Fiber (indexed F) v)≤3:=by
  let j:Copy F:=(secondIds F).symm v
  have eq:secondIds F j=v:=Equiv.apply_symm_apply .. 
  change Fintype.card (Fiber (rename (secondIds F) (graph_ F)) v)≤3
  rw [←eq,PermissionExposedNamedIncidence.degree,NormalBarrier.CircuitOrdinary.occurrences_card]
  exact (degree F j).2
theorem full:Function.Surjective (owner (indexed F)):=by
  intro v;let j:Copy F:=(secondIds F).symm v
  have eq:secondIds F j=v:=Equiv.apply_symm_apply .. 
  have count_:0<Fintype.card (Fiber (indexed F) v):=by
    change 0<Fintype.card (Fiber (rename (secondIds F) (graph_ F)) v)
    rw [←eq,PermissionExposedNamedIncidence.degree,NormalBarrier.CircuitOrdinary.occurrences_card]
    exact (degree F j).1
  obtain ⟨x⟩:=Fintype.card_pos_iff.mp count_;exact ⟨x.val,x.property⟩
theorem charged:total F≤(PermissionIndexedFile.write (indexed F)).length:=by
  let A:=indexed F
  have bound:=Fintype.card_le_of_surjective (owner A) (full F)
  rw [Fintype.card_fin,PermissionDiagonalOrder.measured] at bound
  rw [PermissionIndexedFile.length];change total F≤_+_+_+total A*(_+2)
  have lower:=Nat.le_mul_of_pos_right (total A) (show 0<PermissionIndexedFile.width (total F) (indexed F).length+2 by omega)
  omega
theorem narrow (base:∀c∈F,c.length≤3):∀c∈indexed F,c.length≤3:=by
  intro c hc;obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hc
  exact (List.length_map ..).le.trans (width_ F base r hr)
variable (names:V≃Fin n) (d K:ℕ) (pick:Pin (Edge (loopless (d+1))) K→V) (s:Pin (Edge (loopless (d+1))) K→Bool)
theorem all_raw (v):0<count (GlobalParitySignedHost.raw F names d K pick s) v:=by
  rcases v with old|p
  · let O:=firstOrder F names
    let c:Clause (Clone F):=[(old,false),(next F old,true)]
    have mem:c∈GlobalParityCloneOrders.implications F O:=(GlobalParityCloneOrders.same_rows F O c).mpr
      (by apply List.mem_ofFn.mpr;exact ⟨(Fintype.equivFin _) old,by simp [c]⟩)
    have core:c∈GlobalParityCloneOrders.formula F O:=List.mem_append_right _ mem
    let rename_:Literal (Clone F)→Literal (Clone F⊕Pin (Edge (loopless (d+1))) K):=fun r=>(.inl r.1,r.2)
    have edge:c.map rename_∈GlobalParitySignedHost.raw F names d K pick s:=List.mem_append_left _ (List.mem_map.mpr ⟨_,core,rfl⟩)
    exact OccurrenceCycle.occurs_of_literal _ edge (List.mem_map.mpr ⟨(old,false),by simp [c],rfl⟩) rfl
  · let H:=GlobalParitySignedHost.marked F d K pick
    let b:=fun q=>gates (H q) q (wanted q) (s q)
    have block_:b p∈List.ofFn (fun j=>b ((ids d K).symm j)):=List.mem_ofFn.mpr ⟨ids d K p,by simp⟩
    have row:[(.inr p,s p)]∈(List.ofFn (fun j=>b ((ids d K).symm j))).flatten:=List.mem_flatten.mpr ⟨_,block_,by simp [b,gates]⟩
    exact OccurrenceCycle.occurs_of_literal _ (List.mem_append_right _ row) (List.mem_singleton_self _) rfl
#print axioms models_
#print axioms all_raw
end Paper7.GlobalParityOrderedModels
end


import Paper7.RegionDemandD1Meter
/-! A finite physical program for the whole relative D1 evaluator.
Nine concrete stages occupy the front of the table. The original tensor
routine and other client phases occupy unchanged positions in the suffix. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.D1Frames
open NativeDfsControl NativeDfsControl.Routines Frames D2Frames

theorem install (tail:Fin k→Routine) (ext:Fin k) (C:ℕ):
    ∃ops:Fin (9+k)→Routine,(∀j,ops (Fin.natAdd 9 j)=tail j) ∧
    Nonempty (Core ops (Fin.castAdd k (0:Fin 9)) (Fin.castAdd k (1:Fin 9)) (Fin.natAdd 9 ext) C):=by
  let slot:=fun j:Fin 9=>Fin.castAdd k j
  let extra:=Fin.natAdd 9 ext
  obtain ⟨br⟩:=branches C
  obtain ⟨node⟩:=kernel br.node (slot 0) (slot 1)
  obtain ⟨leaf⟩:=leaf_entry (slot 2)
  obtain ⟨masks⟩:=Mask.site (slot 3) (slot 2)
  obtain ⟨product⟩:=prod_entry (slot 4)
  obtain ⟨factor⟩:=Factor.site (slot 5) (slot 4)
  obtain ⟨owner⟩:=ordinal (slot 6)
  obtain ⟨archive⟩:=archived (slot 7) (slot 8)
  obtain ⟨root⟩:=root_word extra (slot 7)
  obtain ⟨packet⟩:=sealed
  let native:Fin 9→Routine:=![node.routine,leaf.routine,masks.routine,product.routine,factor.routine,
    owner.routine,archive.routine,root.routine,packet.routine]
  let ops:Fin (9+k)→Routine:=Fin.addCases native tail
  have before (j:Fin 9):ops (slot j)=native j:=Fin.addCases_left ..
  refine ⟨ops,fun j=>Fin.addCases_right ..,⟨⟨br,node,before 0,?_⟩⟩⟩
  let alg:Arithmetic ops (slot 1) (slot 2) (slot 3) (slot 4) (slot 5):=
    ⟨leaf,before 1,masks,before 2,product,before 3,factor,before 4⟩
  let vertex:Vertices ops (slot 6) (slot 7) (slot 8) extra:=
    ⟨archive,before 6,root,before 7,packet,before 8⟩
  exact ⟨slot 2,slot 3,slot 4,slot 5,slot 6,slot 7,slot 8,alg,owner,before 5,vertex⟩

end Paper7.RegionHierarchy.Deployment.Demand.D1Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D1Frames.install

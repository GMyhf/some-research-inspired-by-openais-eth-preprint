import Paper7.AlgebraPermissionExposedNativeHost
import Paper7.AlgebraPermissionExposedDoubleFile
import Paper7.AlgebraPermissionExposedNamedReply

/-! Each emitted request contains the exact signed formula and full
nonreflected seat table of its own deterministic native reading. -/
set_option maxRecDepth 8192
namespace Paper7.PermissionExposedNativeQueries
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedNamedIncidence PermissionExposedGeometry
  PermissionExposedNamedFile PermissionExposedNativeSlots PermissionExposedDoubleWire PermissionExposedScheduledSigned
  PermissionTransferRank PermissionTransferTables WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages ReductionLanguages
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {n:ℕ} (F:CNF (Fin n)) (small:∀v,Fintype.card (Fiber F v)≤3) (three:∀c∈F,c.length≤3)
local notation "h" => Fintype.card (Position F)

noncomputable def signedFile (u:Sample h):List Bool:=
  let G:=core F u;let ge:=geometry F small three u
  write (rename (names (U:=ExposureSeats.Units ge.slot) (Equiv.refl _)) (PermissionExposedFile.file G (fun _:ExposureSeats.Units ge.slot=>true)))
noncomputable def sample_ (u:Sample h):Request:=
  (signedFile F small three u,PermissionExposedNativeHost.record (core F u) (PermissionExposedNamedIncidence.small F small u) (narrow F three u))
noncomputable def list_:List Request:=
  if h=0 then [] else if []∈F then [] else (List.finRange (nrow h)).map fun i=>sample_ F small three (axes h i)

theorem refl_ {m:ℕ} (G:CNF (Fin m)):rename (Equiv.refl _) G=G:=by
  have same (c:Clause (Fin m)):c.map (fun p=>(p.1,p.2))=c:=by
    apply List.ext_getElem (List.length_map ..);intro i hi hj;rw [List.getElem_map]
  apply List.ext_getElem (List.length_map ..);intro i hi hj
  simp only [List.getElem_map,Equiv.refl_apply];exact same _

theorem sheet_ (u:Sample h):sheet F u.1.val u.2.1.val u.2.2.val=signedFile F small three u:=by
  let G:=core F u;let ge:=geometry F small three u;let U:=ExposureSeats.Units ge.slot
  let pin:=PermissionExposedSampleSizes.fillers G
  have x:=PermissionExposedNamedFile.actual (U:=U) (Equiv.refl _) G
  rw [refl_ G] at x
  have count:Fintype.card U=pin:=PermissionExposedSampleSizes.physical G ge
  change PermissionIndexedFile.write (padded G pin)=PermissionIndexedFile.write _
  apply Eq.trans _ (congrArg (fun Q=>PermissionIndexedFile.write Q) x.symm)
  exact congrArg (fun t=>write (padded G t)) count.symm

theorem item (i:Fin (nrow h)):
    request F h i.val PermissionExposedNativeHost.program PermissionExposedNativeHost.start PermissionExposedNativeHost.length_=
      sample_ F small three (axes h i):=by
  let u:=axes h i
  rw [request,PermissionExposedDoubleAt.point,dif_pos i.isLt]
  apply Prod.ext
  · exact sheet_ F small three u
  · dsimp only [sample_,PermissionTransferRankList.natural,PermissionExposedHostData.file,Prod.snd,Prod.fst]
    apply PermissionExposedNativeHost.computed (core F u) (PermissionExposedNamedIncidence.small F small u) (narrow F three u)

theorem whole:requests F (total F) PermissionExposedNativeHost.program PermissionExposedNativeHost.start PermissionExposedNativeHost.length_=
    list_ F small three:=by
  rw [←measured F,requests,list_]
  by_cases z:h=0
  · rw [if_pos z,if_pos z]
  rw [if_neg z,if_neg z]
  by_cases bad:[]∈F
  · rw [if_pos bad,if_pos bad]
  rw [if_neg bad,if_neg bad]
  apply List.ext_getElem (by simp only [List.length_map,List.length_range,List.length_finRange])
  intro i hi hj
  rw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_finRange]
  exact item F small three ⟨i,by simpa only [List.length_map,List.length_range] using hi⟩

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,Preparation.PrintsWithin D o f (fun l=>C*(l+1)^e) ∧
    ∀(n:ℕ) (F:CNF (Fin n)) (small:∀v,Fintype.card (Fiber F v)≤3) (three:∀c∈F,c.length≤3),
      n≤(write F).length → Fields.bits (f (Fields.word (write F)))=(list_ F small three).flatMap wire:=by
  obtain ⟨D,o,f,C,e,time,bits⟩:=PermissionExposedDoubleFile.ordinary PermissionExposedNativeHost.program PermissionExposedNativeHost.start PermissionExposedNativeHost.length_
  exact ⟨D,o,f,C,e,time,fun _ F sm th fee=>(bits _ F th fee).trans (congrArg (List.flatMap wire) (whole F sm th))⟩

#print axioms ordinary
#print axioms item
end Paper7.PermissionExposedNativeQueries

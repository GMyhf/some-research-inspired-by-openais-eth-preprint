import Paper7.AlgebraPermissionExposedIndexReader
import Paper7.AlgebraPermissionExposedNativeReduction

/-! One ordinary transducer prints a complete nonadaptive bit-query
batch for the actual fixed negative-one reading. The two compact
fields of every group are decoded into the original signed formula,
its true nonreflected seats and all the explicit legal bit indices. -/
set_option maxRecDepth 8192
namespace Paper7.PermissionExposedBitQueries
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedNamedIncidence PermissionExposedGeometry
  PermissionExposedDoubleWire PermissionTransferRank PermissionTransferTables WordSimulation.MultiTape CounterCode.Stmt.Emitter
  CircuitLanguages Preparation ReductionLanguages
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {n:ℕ} (F:CNF (Fin n)) (small:∀v,Fintype.card (Fiber F v)≤3) (three:∀c∈F,c.length≤3)
local notation "h" => Fintype.card (Position F)
noncomputable def item (u:Sample h) (p P dt:ℕ):Request:=
  (PermissionExposedNativeQueries.signedFile F small three u,PermissionExposedBitPacket.packet (core F u)
    (PermissionExposedNamedIncidence.small F small u) (narrow F three u) p P dt)
noncomputable def batch (p P dt:ℕ):List Request:=
  if h=0 then [] else if []∈F then [] else (List.finRange (nrow h)).map fun r=>item F small three (axes h r) p P dt

def readGroup (xs:List Bool):Option ((Request×List ℕ)×List Bool):=do
  let q←PermissionExposedDoubleWire.parse xs
  let packet←PermissionExposedIndexReader.read_ q.1.2
  if packet.2≠[] then none else return (((q.1.1,packet.1.1),packet.1.2),q.2)

theorem read_fields (a b host suffix:List Bool) (indices:List ℕ)
    (ok:PermissionExposedIndexReader.read_ b=some ((host,indices),[])):
    readGroup (wire (a,b)++suffix)=some (((a,host),indices),suffix):=by
  rw [readGroup,parse_wire]
  change (PermissionExposedIndexReader.read_ b).bind _=_
  rw [ok];rfl

theorem read_item (u:Sample h) (p P dt:ℕ) (suffix:List Bool):
    readGroup (wire (item F small three u p P dt)++suffix)=some
      ((PermissionExposedNativeQueries.sample_ F small three u,List.range (PermissionExposedRun.precision (core F u) p P dt)),suffix):=by
  apply read_fields
  simpa only [List.append_nil] using PermissionExposedIndexReader.original (core F u)
    (PermissionExposedNamedIncidence.small F small u) (narrow F three u) p P dt []

theorem generated (p P dt:ℕ):
    requests F (total F) (PermissionExposedBitPacket.program p P dt) (PermissionExposedBitPacket.start p P dt) (PermissionExposedBitPacket.length_ p P dt)=batch F small three p P dt:=by
  rw [←measured F,requests,batch]
  by_cases z:h=0
  · rw [if_pos z,if_pos z]
  rw [if_neg z,if_neg z]
  by_cases bad:[]∈F
  · rw [if_pos bad,if_pos bad]
  rw [if_neg bad,if_neg bad]
  apply List.ext_getElem (by simp only [List.length_map,List.length_range,List.length_finRange])
  intro i hi hj;rw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_finRange]
  let r:Fin (nrow h):=⟨i,by simpa only [List.length_map,List.length_range] using hi⟩;let u:=axes h r
  rw [request,PermissionExposedDoubleAt.point,dif_pos r.isLt];apply Prod.ext
  · exact PermissionExposedNativeQueries.sheet_ F small three u
  · dsimp only [item,PermissionTransferRankList.natural,PermissionExposedHostData.file,Prod.snd,Prod.fst]
    exact PermissionExposedBitPacket.computed (core F u) (PermissionExposedNamedIncidence.small F small u) (narrow F three u) p P dt

theorem ordinary (p P dt:ℕ):∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun z=>C*(z+1)^e) ∧
    ∀(n:ℕ) (F:CNF (Fin n)) (small:∀v,Fintype.card (Fiber F v)≤3) (three:∀c∈F,c.length≤3),
      n≤(write F).length→Fields.bits (f (Fields.word (write F)))=(batch F small three p P dt).flatMap wire:=by
  obtain ⟨D,o,f,C,e,clock,points⟩:=PermissionExposedDoubleFile.ordinary (PermissionExposedBitPacket.program p P dt)
    (PermissionExposedBitPacket.start p P dt) (PermissionExposedBitPacket.length_ p P dt)
  exact ⟨D,o,f,C,e,clock,fun n F small three charged=>(points n F three charged).trans (congrArg (List.flatMap wire) (generated F small three p P dt))⟩

#print axioms ordinary
#print axioms read_item
end Paper7.PermissionExposedBitQueries

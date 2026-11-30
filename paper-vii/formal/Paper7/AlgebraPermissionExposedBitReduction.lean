import Paper7.AlgebraPermissionExposedBitQueries
import Paper7.AlgebraPermissionExposedSeatRead

/-! The explicitly emitted legal bit indices, interpreted at the
single zero-mode child at the fixed negative-one point, give exactly
the raw words consumed by the original-file return transducer. -/
namespace Paper7.PermissionExposedBitReduction
open NativeBinary DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedNamedIncidence PermissionExposedGeometry
  PermissionExposedReturnedSource PermissionExposedNamedReply PermissionExposedResponseSource PermissionExposedBitQueries
  PermissionTransferRank PermissionTransferTables CircuitLanguages Preparation ReductionLanguages
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {n:ℕ} (F:CNF (Fin n)) (small:∀x,Fintype.card (Fiber F x)≤3) (three:∀c∈F,c.length≤3)
local notation "h" => Fintype.card (Position F)
noncomputable def answerBit (u:Sample h) (p P dt i:ℕ):Bool:=
  let G:=core F u;let g:=geometry F small three u;let w:=PermissionExposedRun.precision G p P dt
  (child G g (fun _:ExposureSeats.Units g.slot=>true) 0:FinitePrecision.Word w).val.testBit i
noncomputable def bits (u:Sample h) (p P dt:ℕ):=let w:=PermissionExposedRun.precision (core F u) p P dt
  (List.range w).map (answerBit F small three u p P dt)

theorem exact_word (u:Sample h) (p P dt:ℕ):
    bits F small three u p P dt=frameAt F u (geometry F small three u) false 0 p P dt:=by
  unfold bits frameAt;dsimp only [Bool.false_eq_true,if_false];rw [NativeBinary.encode,low_digits]
  apply List.ext_getElem (by simp only [List.length_map,List.length_range,List.length_ofFn])
  intro i hi hj;simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn];rfl

noncomputable def raw (p P dt i:ℕ):List Bool:=if hi:i<nrow h then bits F small three (axes h ⟨i,hi⟩) p P dt else []
noncomputable def source (p P dt:ℕ):List Bool:=PermissionExposedEnvelopeFields.wrap F
  (if early F then [] else PermissionExposedResponseTokens.wire (raw F small three p P dt) (nrow h))

theorem actual_source (p P dt:ℕ):source F small three p P dt=
    PermissionExposedNativeReduction.returned F small three (fun _=>false) 0 p P dt:=by
  have same:raw F small three p P dt=replies F (geometry F small three) (fun _=>false) 0 p P dt:=by
    funext j;by_cases hi:j<nrow h
    · rw [raw,dif_pos hi,replies,dif_pos hi];exact exact_word F small three _ p P dt
    · rw [raw,dif_neg hi,replies,dif_neg hi]
  unfold PermissionExposedNativeReduction.returned PermissionExposedEnvelopeCore.tail source;rw [same]

theorem ordinary (p P dt:ℕ):∃D:Decider,∃d:Fin D.k,∃pre:Input→Input,∃E:Decider,∃e:Fin E.k,∃post:Input→Input,
    ∃A b C s K r:ℕ,PrintsWithin D d pre (fun z=>A*(z+1)^b) ∧ PrintsWithin E e post (fun z=>C*(z+1)^s) ∧
    ∀(n:ℕ) (F:CNF (Fin n)) (small:∀x,Fintype.card (Fiber F x)≤3) (three:∀c∈F,c.length≤3),n≤(write F).length→
      Fields.bits (pre (Fields.word (write F)))=(batch F small three p P dt).flatMap PermissionExposedDoubleWire.wire ∧
      let x:=source F small three p P dt
      x.length≤K*((write F).length+1)^r ∧ Fields.bits (post (Fields.word x))=BitStream.low (n+1) (PermissionExposedModelCount.source F) []:=by
  obtain ⟨D,d,pre,A,b,clock,queries⟩:=PermissionExposedBitQueries.ordinary p P dt
  obtain ⟨_,_,_,E,e,post,_,_,C,s,K,r,_,time,answer⟩:=PermissionExposedNativeReduction.ordinary p P dt
  refine ⟨D,d,pre,E,e,post,A,b,C,s,K,r,clock,time,?_⟩
  intro n F small three fee
  refine ⟨queries n F small three fee,?_⟩
  dsimp only;rw [actual_source];exact (answer n F small three fee).2 (fun _=>false) 0

#print axioms ordinary
#print axioms actual_source
end Paper7.PermissionExposedBitReduction

import Paper7.PrecisionTransportPrivateReply

/-! Reassemble output cells only when the physical occupancy bit is
set. This recovers the complete original variable-length value file,
including the empty file, from arbitrary valid integer programs. -/
noncomputable section
namespace Paper7.NativeValueOracle.IntegerFiles
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages
attribute [local irreducible] Prints Computes
theorem to_files {S:Addresses.Family} (exists_:HasArithmetic S):S.FP:=by
  obtain ⟨C,pub,ok⟩:=exists_
  let s:=S.source;let w:=fun a:S.Index=>width_ C a
  let y:=fun a=>Fields.word (S.value a)
  let bit:=fun b a=>AddressCircuit.track (w a) (y a) b
  let ix:=indexed s w
  have raw:Prints ix (fun z=>s z.1):=(copy ix).first
  have addr:Num ix (fun z=>z.2.val):=(copy ix).second
  have one (b:Fin 2):Flag ix (fun z=>bit b z.1 z.2):=by
    have arr:=raw.then_ ((native_track C pub ok b).reindex Sigma.fst)
    apply (at_bit arr addr).congr;intro z
    have range:z.2.val<(List.ofFn (bit b z.1)).length:=by rw [List.length_ofFn];exact z.2.isLt
    change [(List.ofFn (bit b z.1))[z.2.val]?.getD false]=_
    simp only [List.getElem?_eq_getElem range,Option.getD_some,List.getElem_ofFn]
  let emit:=fun a (j:Fin (w a))=>if bit 1 a j then [bit 0 a j] else []
  have piece:Prints ix (fun z=>emit z.1 z.2):=MaskFile.choose (one 1) (one 0) (constant ix [])
  apply (ChoiceGrid.collect s w emit (width_file C pub) piece).congr;intro a
  let cell:=fun j:ℕ=>if RawWriter.sourceCell (y a) (j:ℤ) 1 then [RawWriter.sourceCell (y a) (j:ℤ) 0] else []
  calc
    _=(List.range (w a)).flatMap cell:=by rw [←List.map_coe_finRange,List.flatMap_map];rfl
    _=Fields.bits (y a):=Capped.collect_source (y a) (w a) (ok a).1
    _=_:=Fields.bits_word _
theorem same_class (S:Addresses.Scope) (T:Addresses.SourceTables S):
    (CountsInFP↔S.all.FP) ∧ (S.all.FP↔HasArithmetic S.all) ∧ (HasArithmetic S.all↔CountsInFP):=
  let a:S.all.FP↔CountsInFP:=Addresses.all_iff S T
  let b:S.all.FP↔HasArithmetic S.all:=⟨from_files,to_files⟩
  ⟨a.symm,b,b.symm.trans a⟩
end Paper7.NativeValueOracle.IntegerFiles
#print axioms Paper7.NativeValueOracle.IntegerFiles.same_class

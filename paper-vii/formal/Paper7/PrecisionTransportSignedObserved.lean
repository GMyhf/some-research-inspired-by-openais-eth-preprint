import Paper7.PrecisionTransportResidueObservation
import Paper7.PrecisionTransportSignedPackages

/-! Legal final residues may give the value and occupancy words of an
original address. No intermediate conversion of an integer to a bit
or a bounded private representative occurs in the program semantics. -/
noncomputable section
namespace Paper7.NativeValueOracle.IntegerFiles
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf WordClass.Physical NativeBoolean
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages
attribute [local irreducible] Prints Computes
theorem from_residues (C:Template) (pub:Public C) {S:Addresses.Family} (ok:GivesResidue C S):S.FP:=by
  let s:=S.source;let w:=fun a:S.Index=>width_ C a
  let y:=fun a=>Fields.word (S.value a)
  let bit:=fun b a=>AddressCircuit.track (w a) (y a) b
  let ix:=indexed s w
  have raw:Prints ix (fun z=>s z.1):=(copy ix).first
  have addr:Num ix (fun z=>z.2.val):=(copy ix).second
  have one (b:Fin 2):Flag ix (fun z=>bit b z.1 z.2):=by
    have arr:=raw.then_ ((residue_track C pub ok b).reindex Sigma.fst)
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
namespace Signed
def observed (C:Scheme) (S:Addresses.Family):Prop:=∀a:S.Index,
  let x:=Fields.word (S.source a);let y:=Fields.word (S.value a);let w:=C.width x.1
  y.1≤w ∧ ∀b,(evaluate (C.code b x.1).gates (NativeBoolean.initial (inputPorts x.1) x.2) 0:FinitePrecision.Word w)=
    (FiniteThreshold.number (AddressCircuit.track w y b):ℕ)
def HasWordProgram (S:Addresses.Family):Prop:=∃C:Scheme,Public_ C ∧ observed C S
theorem word_equivalence (S:Addresses.Family):S.FP↔HasWordProgram S:=by
  constructor
  · intro fp;obtain ⟨C,pub,actual⟩:HasSigned S:=(equivalence S).mpr (from_files fp)
    refine ⟨C,pub,fun a=>⟨(actual a).1,fun b=>?_⟩⟩
    simpa only [Int.cast_natCast] using congrArg (fun t:ℤ=>(t:FinitePrecision.Word (C.width (S.source a).length))) ((actual a).2 b)
  · rintro ⟨C,pub,h⟩
    apply from_residues C.normal (C.normal_public pub)
    intro a;refine ⟨(h a).1,fun b=>?_⟩
    let n:=(S.source a).length
    have eq:=(C.code b n).normal_value (NativeBoolean.initial (inputPorts n) (Fields.word (S.source a)).2)
    exact (congrArg (fun t:ℤ=>(t:FinitePrecision.Word (C.width n))) eq).trans ((h a).2 b)
theorem word_same_addresses (S:Addresses.Scope) (T:Addresses.SourceTables S):
    (CountsInFP↔S.all.FP) ∧ (S.all.FP↔HasWordProgram S.all) ∧ (HasWordProgram S.all↔CountsInFP):=
  let a:=Addresses.all_iff S T
  let b:=word_equivalence S.all
  ⟨a.symm,b,b.symm.trans a⟩
end Signed
end Paper7.NativeValueOracle.IntegerFiles
#print axioms Paper7.NativeValueOracle.IntegerFiles.Signed.word_same_addresses

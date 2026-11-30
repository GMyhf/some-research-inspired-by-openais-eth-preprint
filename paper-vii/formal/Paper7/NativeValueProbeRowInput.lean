import Paper7.NativeValueProbeRowGeometry
import Paper7.NativeValueWordCompare
import Paper7.NativeValueBinaryIndex
import Paper7.CircuitOracleWitnessWiden
import Paper7.AlgebraPermissionExposedParameterField

/-! Print each complete row-machine request from the two independent
edge strings and the original mesh/ordinal file. It contains the true
original column slots, assignment bits, modulus and probe argument. -/
noncomputable section
namespace Paper7.NativeValueOracle.ProbeRow
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter NativeDfsLeaf NativeDfsLagrange.Original NativeMatrixRow NativeMoment
open PermissionModulusSchedule CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints PermissionModulusLift.lifted
set_option maxHeartbeats 800000
set_option Elab.async false
def request (r:Edge):Files.Word:=pair (ProbeDirect.rawDraw r.1) (tally r.2.val)
abbrev columns (r:Edge):=ProbeDirect.edges (At r)
abbrev Item:=(r:Edge)×Fin (columns r)
def indexed (v:Item):Files.Word:=pair (request v.1) (tally v.2.val)
def query (r:Edge):ProbeSlots.Edge:=⟨At r,r.2⟩
def queryCol (v:Item):ProbeSlots.Edge:=⟨At v.1,v.2⟩
theorem point_:Prints request (fun r=>ModeSample.raw (At r)):=(copy request).first.first
theorem rowQuery:Prints request (fun r=>ProbeSlots.request (query r)):=point_.both (copy request).second
theorem colQuery:Prints indexed (fun v=>ProbeSlots.request (queryCol v)):=(copy indexed).first.first.first.both (copy indexed).second

theorem same_file:Prints indexed (fun v=>[same v.1 v.2]):=by
  let A:=fun v:Item=>ProbeSlots.out false (queryCol v)
  let B:=fun v:Item=>ProbeSlots.out false (query v.1)
  have one:Prints indexed A:=colQuery.then_ ((ProbeSlots.measured false).reindex queryCol)
  have two:Prints indexed B:=(copy indexed).first.then_ ((rowQuery.then_ ((ProbeSlots.measured false).reindex query)).reindex Sigma.fst)
  apply ((one.both two).then_ (WordCompare.equal.reindex (fun v:Item=>(A v,B v)))).congr
  intro v;apply congrArg (fun b=>[b]);apply Bool.eq_iff_iff.mpr;rw [same,decide_eq_true_eq,decide_eq_true_eq]
  let e:=loc v.1;let j:=v.2;let i:=v.1.2;let P:=ProbeSlots.packets_ (At v.1)
  change CircuitEncoding.Code.field P.size (e j).1.val=CircuitEncoding.Code.field P.size (e i).1.val ↔ (e j).1=(e i).1
  constructor
  · intro h;apply Fin.ext;have bytes:=congrArg BinaryIndex.value h
    rw [BinaryIndex.field_val _ _ ((e j).1.isLt.trans_le (Nat.lt_size_self P).le),
      BinaryIndex.field_val _ _ ((e i).1.isLt.trans_le (Nat.lt_size_self P).le)] at bytes;exact bytes
  · intro h;rw [h]

theorem bitAt {α:Type} (src:α→Files.Word) (n:α→ℕ) (x:(a:α)→Fin (n a)→Bool) (j:(a:α)→Fin (n a))
    (word_:Prints src (fun a=>List.ofFn (x a))) (idx:Prints src (fun a=>tally (j a).val)):
    Prints src (fun a=>[x a (j a)]):=by
  let ns:=fun a=>(![ (j a).val ]:Fin 1→ℕ)
  have dims (z:Fin 1):Prints src (fun a=>tally (ns a z)):=by fin_cases z;exact idx
  obtain ⟨D,o,F,C,k,clk,out⟩:=PermissionExposedSliceFile.ordinary (.empty:Family 1) (by decide) (.var 0) (.constant 1)
  apply (frame src (by decide:1≤252) ns (fun a=>List.ofFn (x a)) dims word_).raw clk
  intro a;apply (out (ns a) _).trans;change [memory (List.ofFn (x a)) (↑(j a).val:ℤ)]=_
  exact congrArg (fun b=>[b]) (GlobalParityBareModulusData.read_random (x a) (j a))
theorem x_file:Prints indexed (fun v=>[(ProbeDirect.cut v.1.1).1 v.2]):=
  bitAt indexed (fun v=>columns v.1) (fun v=>(ProbeDirect.cut v.1.1).1) Sigma.snd
    ((copy indexed).first.first.then_ (ProbeDirect.split.first.reindex (fun v:Item=>v.1.1))) (copy indexed).second
theorem y_file:Prints request (fun r=>[(ProbeDirect.cut r.1).2 r.2]):=
  bitAt request columns (fun r=>(ProbeDirect.cut r.1).2) Sigma.snd
    ((copy request).first.then_ (ProbeDirect.split.second.reindex (fun r:Edge=>r.1))) (copy request).second
theorem flag_file:Prints indexed (fun v=>[flag v.1 v.2]):=by
  apply (MaskFile.choose same_file x_file (constant indexed [false])).congr;intro v;cases h:same v.1 v.2 <;>simp [flag,h]

def field0 (q:ProbeSlots.Edge):Files.Word:=(BitStream.low (q.1.level.s.a+1) (ProbeSlots.name true q) []).reverse
theorem slot_file:Prints ProbeSlots.request field0:=by
  apply ((constant ProbeSlots.request [false]).append (ProbeSlots.measured true)).congr;intro q
  let x:=(ProbeSlots.placement_ q.1 q.2).2
  change false::CircuitEncoding.Code.field q.1.level.s.a x.val=(BitStream.low (q.1.level.s.a+1) x.val []).reverse
  rw [←Relativized.WitnessSearch.leading_zero _ _ x.isLt]
  exact PermissionExposedParameterField.field_reverse _ _ (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
theorem front:Prints request (fun r=>(BitStream.low ((At r).level.s.a+1) ((G r).rowSlot (p r) (i r)).val []).reverse):=
  (rowQuery.then_ (slot_file.reindex query)).congr (fun r=>congrArg (fun n=>(BitStream.low ((At r).level.s.a+1) n []).reverse) (row_slot r).symm)
def colField (v:Item):Files.Word:=(BitStream.low ((At v.1).level.s.a+1) ((G v.1).colSlot (p v.1) (cols v.1 v.2)).val []).reverse
theorem col_field:Prints indexed colField:=by
  have c:=colQuery.then_ (slot_file.reindex queryCol)
  have r:Prints indexed (fun v=>field0 (query v.1)):=(copy indexed).first.then_ ((rowQuery.then_ (slot_file.reindex query)).reindex Sigma.fst)
  apply (MaskFile.choose same_file c r).congr;intro v
  unfold colField;rw [col_slot];cases h:same v.1 v.2 <;>rfl
def arg (q:ModeSample.At):Probe.Data:=((q.level.q q.t).visit q.j).arg
theorem dataFile:Prints ModeSample.raw (fun q=>(arg q).payload):=by
  let visit:=fun q:ModeSample.At=>(q.level.q q.t).visit q.j
  have call:Prints ModeSample.raw (fun q=>(visit q).file):=
    ((copy ModeSample.raw).first.second.both (constant ModeSample.raw [])).both (copy ModeSample.raw).second
  exact call.then_ (Visit.payload.reindex visit)
def input (r:Edge):Files.Word:=NativeMatrixRow.sourceFile (At r).level.s.a ((G r).rowSlot (p r) (i r)).val
  (fun j=>((G r).colSlot (p r) (cols r j)).val) (flag r) (arg (At r)).payload
theorem length_:Prints request (fun r=>tally (columns r)):=point_.then_ ((ProbeRaised.field_ 0).reindex At)
theorem complete:Prints request input:=by
  let ca:=fun (r:Edge) (j:Fin (columns r))=>colField ⟨r,j⟩
  let ba:=fun (r:Edge) (j:Fin (columns r))=>[flag r j]
  have C:=ChoiceGrid.collect request columns ca length_ col_field
  have X:=ChoiceGrid.collect request columns ba length_ flag_file
  apply (front.append (C.append (X.append (point_.then_ (dataFile.reindex At))))).congr
  intro r;congr 1;apply congrArg₂ List.append
  · change (List.finRange (columns r)).flatMap _=(List.range (columns r)).flatMap _
    rw [←List.map_coe_finRange,List.flatMap_map];apply List.flatMap_congr;intro j _
    simp only [NativeMatrixRow.natFile,NativeMoment.natFile,dif_pos j.isLt];rfl
  · apply congrArg (·++(arg (At r)).payload)
    change (List.finRange (columns r)).flatMap (fun j=>[flag r j])=List.ofFn _
    rw [←List.map_eq_flatMap,←List.ofFn_eq_map];apply congrArg List.ofFn;funext j
    simp only [NativeMatrixRow.boolFile,NativeMoment.boolFile,dif_pos j.isLt]
end Paper7.NativeValueOracle.ProbeRow
#print axioms Paper7.NativeValueOracle.ProbeRow.complete
#print axioms Paper7.NativeValueOracle.ProbeRow.y_file

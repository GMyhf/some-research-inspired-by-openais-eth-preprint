import Paper7.NativeValueFixedDensity
import Paper7.NativeValueChoiceBudgets
import Paper7.NativeValueBinaryIndex
import Paper7.MainUniformLabelNumbers
import Paper7.PermissionBareHeaderBytes
import Paper7.NativeDfsUnaryRecordList

/-! The arbitrary width-three input is one actual indexed CNF. Its declared
variable bound may be exponentially larger than the occupied file; keep that
field in binary and decode only its genuinely small clause count. -/
noncomputable section
namespace Paper7.NativeValueOracle.CNFPad
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
  DefinitionalCNF CircuitEncoding.Code MainUniform Numbers NativeDfsLeaf
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 1200000

structure Job where
  n:ℕ
  F:CNF (Fin n)
  three:∀c∈F,c.length≤3

def Job.m (p:Job):ℕ:=p.F.length
def Job.b (p:Job):ℕ:=PermissionIndexedFile.width p.n p.m
def raw (p:Job):Files.Word:=PermissionIndexedFile.write p.F
def Job.rest (p:Job):Files.Word:=field p.b p.n++(field p.b p.m++PermissionIndexedFile.clauses p.b p.F)

theorem old_range (p:Job):p.n+p.m<2^p.b:=by
  exact Nat.lt_of_succ_le (Nat.le_pow_clog (by decide:1<2) (p.n+p.m+1))

theorem contents(p:Job):raw p=Fields.unary p.b++p.rest:=by
  simp only [raw,Job.rest,PermissionIndexedFile.write,Job.b,Job.m,Fields.unary,List.append_assoc]

theorem width_file:Prints raw (fun p=>tally p.b):=by
  apply ((copy raw).congr contents).then_ (unaryHead Job.b Job.rest)

theorem fields_file:Prints raw Job.rest:=((copy raw).congr contents).then_ (unaryTail Job.b Job.rest)

theorem variables_binary:Prints raw (fun p=>field p.b p.n):=by
  let nword:=fun p:Job=>field p.b p.n
  let tail_:=fun p:Job=>field p.b p.m++PermissionIndexedFile.clauses p.b p.F
  have data_:Computes raw (fun p=>([]:Files.Word)++(nword p++tail_ p)):=fields_file.computes
  have size_:N raw (fun p=>(nword p).length):=
    width_file.computes.congr (fun p=>congrArg tally (field_length p.b p.n).symm)
  exact Capped.totalize (between (l:=fun _:Job=>([]:Files.Word)) (const raw 0) size_ data_)

theorem clauses_binary:Prints raw (fun p=>field p.b p.m):=by
  let off:=fun p:Job=>field p.b p.n
  let middle:=fun p:Job=>field p.b p.m
  have data_:Computes raw (fun p=>off p++(middle p++PermissionIndexedFile.clauses p.b p.F)):=fields_file.computes
  have off_:N raw (fun p=>(off p).length):=width_file.computes.congr (fun _=>congrArg tally (field_length ..).symm)
  have mid_:N raw (fun p=>(middle p).length):=width_file.computes.congr (fun _=>congrArg tally (field_length ..).symm)
  exact Capped.totalize (between off_ mid_ data_)

/-- Decode a compact arbitrary-width unsigned word only under a measured cap.
Each admissible candidate is encoded in a common, sufficiently long field. -/
theorem bounded_number {α:Type} (s f:α→Files.Word) (limit:α→ℕ)
    (bits:Prints s f) (size_:Prints s (fun x=>tally (limit x))) (small:∀x,BinaryIndex.value (f x)≤limit x):
    Prints s (fun x=>tally (BinaryIndex.value (f x))):=by
  let I:=Σx,Fin (limit x+1)
  let source:=fun j:I=>pair (s j.1) (tally j.2.val)
  let zeroes:=fun x=>List.replicate (limit x+1) false
  let wide:=fun x=>zeroes x++f x
  have pad:Prints s zeroes:=by
    apply (size_.successor.then_ (substitute _ (fun _=>[false]))).congr
    intro x;simp only [←List.map_eq_flatMap,List.map_const',tally,List.length_replicate,zeroes]
  have word_:Prints s wide:=pad.append bits
  have gen:Prints source (fun j=>field (wide j.1).length j.2.val):=by
    apply binaryId source _ _ ((copy source).first.then_ (word_.length_.reindex Sigma.fst)) (copy source).second
    intro j
    have haveRoom:limit j.1+1≤(wide j.1).length:=by simp [wide,zeroes]
    exact j.2.isLt.trans (haveRoom.trans_lt Nat.lt_two_pow_self)
  have code:Prints source (fun j=>wide j.1):=(copy source).first.then_ (word_.reindex Sigma.fst)
  have flag:Prints source (fun j=>[decide (j.2.val=BinaryIndex.value (f j.1))]):=by
    apply ((gen.both code).then_ (WordCompare.equal.reindex (fun j:I=>(field (wide j.1).length j.2.val,wide j.1)))).congr
    intro j;apply congrArg (fun b=>[b]);apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have fits:j.2.val<2^(wide j.1).length:=j.2.isLt.trans ((show limit j.1+1≤(wide j.1).length by simp [wide,zeroes]).trans_lt Nat.lt_two_pow_self)
    have v:BinaryIndex.value (wide j.1)=BinaryIndex.value (f j.1):=BinaryIndex.zero_lead _ _
    constructor
    · intro eq;exact (BinaryIndex.field_val _ _ fits).symm.trans ((congrArg BinaryIndex.value eq).trans v)
    · intro eq;rw [eq,←v,BinaryIndex.own]
  let part:=(fun (x:α) (j:Fin (limit x+1))=>if j.val=BinaryIndex.value (f x) then j.val else 0)
  have entry:Prints source (fun j=>tally (part j.1 j.2)):=by
    apply (MaskFile.choose flag (copy source).second (constant source [])).congr
    intro j;by_cases h:j.2.val=BinaryIndex.value (f j.1) <;>simp [part,h,tally]
  apply (ChoiceGrid.sum_file part size_.successor entry).congr
  intro x;apply congrArg tally
  let hit:Fin (limit x+1):=⟨_,Nat.lt_succ_of_le (small x)⟩
  have same (i:Fin (limit x+1)):(i.val=BinaryIndex.value (f x)) ↔ i=hit:=⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
  simp only [part,same,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem count_file:Prints raw (fun p=>tally p.m):=by
  have values(p:Job):BinaryIndex.value (field p.b p.m)=p.m:=BinaryIndex.field_val _ _ (by have:=old_range p;omega)
  apply (bounded_number raw _ (fun p=>(raw p).length) clauses_binary (copy raw).length_ (fun p=>?_)).congr
  · intro p;rw [values]
  · rw [values];exact (PermissionBareHeader.limits p.F).2

end Paper7.NativeValueOracle.CNFPad
#print axioms Paper7.NativeValueOracle.CNFPad.variables_binary
#print axioms Paper7.NativeValueOracle.CNFPad.bounded_number
#print axioms Paper7.NativeValueOracle.CNFPad.count_file

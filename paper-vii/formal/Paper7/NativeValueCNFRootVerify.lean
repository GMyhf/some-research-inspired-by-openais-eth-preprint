import Paper7.NativeValueCNFPaddingFile
import Paper7.NativeValueOrdinaryCounting
import Paper7.MainUniformScanTests

/-! The fixed-density terminal address carries its actual precision and one
compact signed formula. Its ordinary accepting-witness verifier rereads
all literal bits and tests the supplied assignment, including unused
coordinates; the root count is an honest ordinary #P value. -/
noncomputable section
namespace Paper7.NativeValueOracle.CNFRoot
open NativeDfsControl NativeDfsControl.Files MainUniform ScanTests Numbers CircuitLanguages CircuitLanguages.Preparation
  DefinitionalCNF CNFPad NativeDfsLeaf ReductionLanguages
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 1100000

def source (p:CNFPad.Job):Files.Word:=pair (tally (p.n+1)) (CNFPad.raw p)

theorem width_:Prints source (fun p=>tally p.n):=(copy source).first.then_ (predecessor CNFPad.Job.n)
abbrev Assignment:=(p:CNFPad.Job)×(Fin p.n→Bool)
def input (z:Assignment):Files.Word:=pair (source z.1) (List.ofFn z.2)
abbrev Row:=(z:Assignment)×Fin z.1.m
def rowSource (r:Row):Files.Word:=pair (input r.1) (tally r.2.val)
def row (r:Row):CNFPad.Row:=⟨r.1.1,r.2⟩
abbrev LiteralAt:=(r:Row)×Fin (row r).length
def litSource (i:LiteralAt):Files.Word:=pair (rowSource i.1) (tally i.2.val)
def lit (i:LiteralAt):CNFPad.Lit:=⟨row i.1,i.2⟩

theorem row_file:Prints rowSource (CNFPad.source∘row):=(copy rowSource).first.first.second.both (copy rowSource).second

theorem lit_file:Prints litSource (CNFPad.literalSource∘lit):=
  ((copy litSource).first.then_ (row_file.reindex (fun i:LiteralAt=>i.1))).both (copy litSource).second

theorem tested:Prints litSource (fun i=>[literalValue i.1.1.2 (lit i).value]):=by
  let w:=fun i:LiteralAt=>i.1.1.1.n
  let name:=fun i:LiteralAt=>(lit i).value.1
  let bits:=fun i:LiteralAt=>CircuitEncoding.Code.field i.1.1.1.b (name i).val
  have id_:Prints litSource bits:=lit_file.then_ (name_file.reindex lit)
  have data_:Prints litSource (fun i=>List.ofFn i.1.1.2):=(copy litSource).first.first.second
  have dims:Prints litSource (fun i=>tally (w i)):=data_.length_.congr (fun i=>congrArg tally List.length_ofFn)
  have true_name(i:LiteralAt):BinaryIndex.value (bits i)=(name i).val:=BinaryIndex.field_val _ _
    (by have:=old_range i.1.1.1;have hx:(name i).val < i.1.1.1.n:=(name i).isLt;omega)
  have pos:Prints litSource (fun i=>tally (name i).val):=by
    apply (bounded_number litSource bits w id_ dims (fun i=>?_)).congr
    · intro i;rw [true_name]
    · rw [true_name];exact (name i).isLt.le
  have value:=ProbeRow.bitAt litSource w (fun i=>i.1.1.2) name data_ pos
  have negative:=Capped.totalize (PermissionBridgeOrdinary.negate value.computes)
  apply (MaskFile.choose (lit_file.then_ (sign_file.reindex lit)) value negative).congr
  intro i;cases h:(lit i).value.2 <;>simp only [literalValue,h,Bool.false_eq_true,if_false,if_true,name]

theorem some_bit {α:Type} {s:α→Files.Word} {n:α→ℕ} (f:(x:α)→Fin (n x)→Bool) (size_:Prints s (fun x=>tally (n x)))
    (each_:Prints (fun z:Σx,Fin (n x)=>pair (s z.1) (tally z.2.val)) (fun z=>[f z.1 z.2])):
    Prints s (fun x=>[decide (∃j,f x j=true)]):=by
  let no:=PermissionBridgeOrdinary.negate each_.computes
  have all_:=every s n (fun x j=> !f x j) size_.computes no
  apply (Capped.totalize (PermissionBridgeOrdinary.negate all_)).congr
  intro x;apply congrArg (fun b=>[b]);apply Bool.eq_iff_iff.mpr;simp

theorem clause_file:Prints rowSource (fun r=>[clauseValue r.1.2 r.1.1.F[r.2]]):=by
  have n:=row_file.then_ (arity_file.reindex row)
  apply (some_bit (fun r:Row=>fun j:Fin (row r).length=>literalValue r.1.2 (lit ⟨r,j⟩).value) n tested).congr
  intro r;apply congrArg (fun b=>[b]);apply Bool.eq_iff_iff.mpr
  simp only [clauseValue,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨j,h⟩;exact ⟨_,List.getElem_mem j.isLt,h⟩
  · rintro ⟨x,h,yes⟩;obtain ⟨j,eq⟩:=List.mem_iff_get.mp h;refine ⟨j,?_⟩;change literalValue r.1.2 (r.1.1.F[r.2].get j)=true;rw [eq];exact yes

def accepts (z:Assignment):Bool:=z.1.F.all (clauseValue z.2)
theorem accepted (z:Assignment):accepts z=true ↔ Holds z.1.F z.2:=List.all_eq_true

theorem verifier:Prints input (fun z=>[accepts z]):=by
  have size_:Prints input (fun z=>tally z.1.m):=(copy input).first.second.then_ (count_file.reindex Sigma.fst)
  apply (Capped.totalize (every input _ (fun z:Assignment=>fun j:Fin z.1.m=>clauseValue z.2 z.1.F[j]) size_.computes clause_file.computes)).congr
  intro z;apply congrArg (fun b=>[b]);apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,accepted]
  constructor
  · intro all_ c hc;obtain ⟨j,rfl⟩:=List.mem_iff_get.mp hc;exact all_ j
  · exact fun all_ j=>all_ _ (List.getElem_mem j.isLt)

theorem sharp:∃F:Input→ℕ,ReductionLanguages.SharpP F ∧ ∀p:CNFPad.Job,F (Fields.word (source p))=FixedDensity.num p.F:=by
  obtain ⟨F,ok,correct⟩:=Padding.ordinary source CNFPad.Job.n width_ accepts verifier
  exact ⟨F,ok,fun p=>(correct p).trans (Nat.card_congr (Equiv.subtypeEquivRight (fun x=>accepted ⟨p,x⟩)))⟩

def output (p:CNFPad.Job):Files.Word:=Fields.natField (FixedDensity.num p.F)
theorem ordinary (hyp:CountsInFP):Prints source output:=by
  obtain ⟨F,h,same⟩:=sharp
  let q:=fun p=>Fields.word (source p)
  have file:Prints source (Fields.bits∘q):=(copy source).congr (fun _=>(Fields.bits_word _).symm)
  apply (file.then_ ((hyp F h).reindex q)).congr
  intro p;exact congrArg Fields.natField (same p)

end Paper7.NativeValueOracle.CNFRoot
#print axioms Paper7.NativeValueOracle.CNFRoot.verifier
#print axioms Paper7.NativeValueOracle.CNFRoot.sharp
#print axioms Paper7.NativeValueOracle.CNFRoot.ordinary

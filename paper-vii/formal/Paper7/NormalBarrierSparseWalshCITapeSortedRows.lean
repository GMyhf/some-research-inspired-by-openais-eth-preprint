import Paper7.NormalBarrierSparseWalshCITapeFinitePass
import Paper7.NormalBarrierSparseWalshCITapeRadixFile

/-! Remove complete sort keys from the stable sorter's packed result
and emit the standard self-delimiting payload list. The filter uses
six states, handles empty keys and payloads, and works on empty input. -/
namespace Paper7.NormalBarrier.SparseWalshCI.SortedRows
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open TapeRadix RadixInput ReductionLanguages

inductive Mode | key | data_ | keyBit | dataBit | keyMark | dataMark deriving DecidableEq,Fintype
def at_ : Bool→Mode | false=>.key | true=>.data_
def code:Mode→Word
  | .key=>[] | .data_=>[false] | .keyBit=>[true] | .dataBit=>[false,false] | .keyMark=>[false,true] | .dataMark=>[true,true]
def transition:Mode→Bool→Mode×Option Bool
  | .key,b=>(if b then .keyMark else .keyBit,none)
  | .data_,b=>(if b then .dataMark else .dataBit,some !b)
  | .keyBit,_=>(.key,none)
  | .dataBit,b=>(.data_,some b)
  | .keyMark,b=>(at_ b,none)
  | .dataMark,b=>(at_ b,none)
def close : Mode→Option Bool | .data_=>some false | _=>none
def pass:FinitePass.Spec Mode:=⟨.key,code,rfl,transition,close⟩

theorem letters (f:Bool) (xs:Word):
    FinitePass.scan pass (at_ f) (packed (bits xs))=(at_ f,if f then Scratch.Map.pairs xs else []) := by
  cases f <;> induction xs with
  | nil=>rfl
  | cons x xs ih=>
    change FinitePass.scan pass _ (false::x::packed (bits xs))=_
    simp only [FinitePass.scan,pass,transition,at_,Bool.false_eq_true,if_false,Bool.not_false,Option.toList_some,Option.toList_none,List.nil_append,List.singleton_append] at ih ⊢
    rw [ih] <;> rfl

theorem row_ (f:Bool) (r:Record_):FinitePass.scan pass (at_ f) (packed (TapeRadix.row r))=
    (.data_,(if f then [false] else [])++Scratch.Map.pairs r.2) := by
  have raw:packed (TapeRadix.row r)=[true,false]++(packed (bits r.1)++([true,true]++packed (bits r.2))):=by
    simp [packed,TapeRadix.row,tag,fence,List.append_assoc]
  have tag_ (b:Bool):FinitePass.scan pass (at_ b) [true,false]=(.key,if b then [false] else []):=by cases b <;>rfl
  have fence_:FinitePass.scan pass .key [true,true]=(.data_,[]):=rfl
  have key_:FinitePass.scan pass .key (packed (bits r.1))=(.key,[]):=letters false _
  have data_:FinitePass.scan pass .data_ (packed (bits r.2))=(.data_,Scratch.Map.pairs r.2):=letters true _
  simp only [raw,FinitePass.append,tag_,key_,fence_,data_,List.nil_append]

theorem groups (f:Bool) (rs:List Record_):
    let u:=FinitePass.scan pass (at_ f) (packed (file rs))
    u.2++(close u.1).toList=(if f then [false] else [])++Scratch.Map.records (rs.map Prod.snd) := by
  induction rs generalizing f with
  | nil=>cases f <;>rfl
  | cons r rs ih=>
    have cat:packed (file (r::rs))=packed (TapeRadix.row r)++packed (file rs):=by simp [file_cons,packed]
    simp only [cat,FinitePass.append,row_,List.map_cons]
    have next_:=ih true
    dsimp only [at_] at next_
    simp only [List.append_assoc,next_,if_true,Scratch.Map.records,Scratch.Map.record,List.flatMap_cons,List.singleton_append]

theorem physical : ∃D:Decider,∃o:Fin D.k,∃A:ℕ,∀rs:List Record_,
    let x:=packed (file rs)
    ∃t≤(x.length+1)*A,FileCall.Returns D o (Fields.word x)
      (Fields.word (Scratch.Map.records (rs.map Prod.snd))) t t := by
  have uniq:Function.Injective code:=by intro a b;cases a <;>cases b <;>simp [code]
  obtain ⟨D,o,A,run⟩:=FinitePass.physical pass uniq
  refine ⟨D,o,A,?_⟩;intro rs
  have eq_:FinitePass.result pass (packed (file rs))=Scratch.Map.records (rs.map Prod.snd):=groups false rs
  rw [←eq_];exact run _

end Paper7.NormalBarrier.SparseWalshCI.SortedRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.SortedRows.physical


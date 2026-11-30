import Paper7.CircuitOracleTaggedScan
import Paper7.CircuitLanguageLengthBinary
import Paper7.CircuitLanguageDecoderTape
import Paper7.CircuitLanguageExplicitLayout

/-! Given an explicitly listed input declaration, recover the exact m
from its initial unary run and write its self-delimiting binary field in
front of the intact original file, using no separate parameter head. -/
namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ListedHeader
open Relativized Relativized.Counter Counter.Tagged ReductionLanguages WordSimulation.MultiTape
def first : Piece 0:=.ofCode (Tagged.copy id)
def extract:=warm first
def port_:Fin extract.k:=Counter.port 0

theorem extracted (w : ℕ) (tail : Word):let y:=List.replicate w true;let x:=Fields.word (Fields.unary w++tail)
    Decoder.At extract port_ x (Fields.word y) (2*w+4):=by
  let y:=List.replicate w true
  let xs:=Fields.unary w++tail
  let x:=Fields.word xs
  have path:=Tagged.interval [] y (false::tail) [] id (fun _=>false) (by intro b hb;exact List.eq_of_mem_replicate hb)
  have init:Tagged.dataAt 0 []=(Data.empty:Data 0):=by unfold Tagged.dataAt Data.empty;congr 1;funext i;exact i.elim0
  have stop:=Tagged.end_false y tail y
  have e:xs=y++false::tail:=by simp only [xs,Fields.unary,y,List.append_assoc,List.singleton_append]
  have run_:Runs first x (fun _=>false) Data.empty (Tagged.dataAt w y) w:=by
    refine ⟨(0:Fin 1),w,le_rfl,?_,?_⟩
    · dsimp only [x];rw [e];simpa only [List.nil_append,List.length_nil,Nat.zero_add,y,List.length_replicate,init] using path
    · dsimp only [x];rw [e];simpa only [y,List.length_replicate] using stop
  obtain ⟨t,cap,done,zero,bytes⟩:=warmed run_
  have length_:y.length=w:=List.length_replicate
  exact ⟨t,by change t≤w+y.length+4 at cap;omega,done,zero,bytes⟩

def binary:=call extract port_ (warm BinaryLength.program)
def digits_:Fin binary.k:=slot port_ (Counter.port 13)
def machine:=PairMedia.pack binary digits_
def out:Fin machine.k:=PairMedia.port binary digits_

theorem packed:∃C d : ℕ,∀(w : ℕ) (tail : Word),let x:=Fields.word (Fields.unary w++tail)
    Decoder.At machine out x (Fields.word (Fields.natField w++Fields.bits x)) (C*(x.1+1)^d):=by
  obtain ⟨a,b,cost⟩:=BinaryLength.polynomial
  have poly:PolyBound (fun n=>3*n+5+1+(2*n+4+1+a*(n+1)^b)+1+(5*(n+1)+2*n+6)):=by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,d,full⟩:=poly
  refine ⟨C,d,?_⟩;intro w tail
  let x:=Fields.word (Fields.unary w++tail)
  let f:=Fields.word (List.replicate w true)
  let y:=BinaryLength.natInput w
  have fw:f.1=w:=List.length_replicate
  have bLen:y.1=Fields.width w:=CircuitEncoding.Code.field_length ..
  have read_:Decoder.At (warm BinaryLength.program) (Counter.port 13) f y (BinaryLength.full w):=by
    have g:=BinaryLength.physical f
    change Decoder.At (warm BinaryLength.program) (Counter.port 13) f (BinaryLength.natInput f.1) (BinaryLength.full f.1) at g
    rw [fw] at g;exact g
  have pack:=Decoder.packed (Decoder.thenAt (extracted w tail) read_)
  have eq:Tagged.pairWord (Fields.bits y) (Fields.bits x)=Fields.natField w++Fields.bits x:=by
    change Tagged.pairWord (Fields.bits (Fields.word (BinaryLength.digits w))) _=_
    rw [Fields.bits_word];simp only [Tagged.pairWord,Fields.natField,BinaryLength.digits,CircuitEncoding.Code.field_length,List.append_assoc]
  rw [eq] at pack
  obtain ⟨t,ht,rest⟩:=pack
  have le:w≤x.1:=by change w≤(Fields.unary w++tail).length;simp [Fields.unary]
  have width_:Fields.width w≤x.1+1:=(Nat.add_le_add_right (Nat.log2_le_self w) 1).trans (Nat.add_le_add_right le 1)
  have bc:(BinaryLength.full w)≤a*(x.1+1)^b:=(cost w).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  change t≤3*x.1+5+1+(2*w+4+1+BinaryLength.full w)+1+PairMedia.fee y.1 x.1 at ht
  rw [PairMedia.fee,bLen] at ht
  exact ⟨t,(show t≤3*x.1+5+1+(2*x.1+4+1+a*(x.1+1)^b)+1+(5*(x.1+1)+2*x.1+6) by omega).trans (full x.1),rest⟩

end Paper7.CircuitLanguages.Preparation.CountCompiler.ListedHeader
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ListedHeader.packed

import Paper7.CircuitLanguagePrimeGenerator
import Paper7.CircuitLanguageSparseExceptions

/-! The generator appends one malformed short query exactly on a
negative exceptional input. Its finite control is obtained by exhaustive
evaluation of the specified original verifier at bounded lengths. -/
namespace Paper7.CircuitLanguages.Preparation.Exceptions
open Relativized Counter ReductionLanguages

def suffix (V : Verifier) (a e B : ℕ) (x : Input) : List Word :=
  if x.1<B ∧ test V a e x=false then [[]] else []
def list (V : Verifier) (a e B k : ℕ) (x : Input) :=
  Sparse.questions x.2 (Fields.root k x.1)++suffix V a e B x
def more (V : Verifier) (a e B k : ℕ) := (PrimeStream.machine k).thenDo (code V a e 18 B [])
def time (B k n : ℕ) := PrimeStream.rawFee k n+1+5*(B+1)
def price (B k n : ℕ) := time B k n+time B k n+4

theorem suffix_bytes (V : Verifier) (a e B : ℕ) (x : Input) :
    extra V a e B [] (Fields.bits x)=Scratch.Map.records (suffix V a e B x) := by
  unfold extra suffix fail
  rw [List.nil_append,Fields.word_bits,show (Fields.bits x).length=x.1 from List.length_ofFn]
  cases h:test V a e x <;>by_cases short:x.1<B <;>simp [short,Scratch.Map.records,Scratch.Map.record,Scratch.Map.pairs]

set_option maxRecDepth 10000
set_option maxHeartbeats 7500000

theorem decorated (V : Verifier) (a e B k : ℕ) (x : Input) (A : Word→Bool) :
    ∃s : Data 18,Runs (more V a e B k) x A Data.empty s (time B k x.1) ∧
      s.word=Scratch.Map.records (list V a e B k x) := by
  let n:=x.1
  let d:=Fields.root k n
  let Q:=Sparse.quantity n d
  let p:=PrimeStop.stop Q
  let out:=Batch.source x k
  let g:=PrimeStream.params n d 0 p 0 0
  let s:=PrimeStream.hold n d 0 p 0 0 out 0
  have gen : Runs (PrimeStream.machine k) x A Data.empty s (PrimeStream.rawFee k n):=PrimeStream.joined k x A
  obtain ⟨t,path,w⟩:=walks V a e 18 B [] (Fields.bits x) out ((PrimeStream.top g out).reg) A
  simp only [List.nil_append,Fields.word_bits,List.length_nil,Nat.cast_zero] at path
  have real : Runs (code V a e 18 B []) x A s t (5*(B+1)):=path
  refine ⟨t,run_join (a:=PrimeStream.machine k) (b:=code V a e 18 B []) gen real,?_⟩
  rw [w,suffix_bytes]
  exact List.flatMap_append.symm

theorem printed (V : Verifier) (a e B k : ℕ) : PrintsWithin (warm (more V a e B k)) (port 18)
    (fun x=>Fields.word (Scratch.Map.records (list V a e B k x))) (price B k) := by
  apply compiled_print _ _ (time B k) (time B k)
  · intro x;obtain ⟨s,h,word⟩:=decorated V a e B k x (fun _=>false);rw [Fields.bits_word];exact ⟨s,h,word⟩
  · intro x;obtain ⟨s,h,word⟩:=decorated V a e B k x (fun _=>false)
    have le:=PrimeStream.digit_count h
    rw [word] at le;simpa only [Fields.word,Data.empty,List.length_nil,Nat.zero_add] using le
end Paper7.CircuitLanguages.Preparation.Exceptions
#print axioms Paper7.CircuitLanguages.Preparation.Exceptions.printed

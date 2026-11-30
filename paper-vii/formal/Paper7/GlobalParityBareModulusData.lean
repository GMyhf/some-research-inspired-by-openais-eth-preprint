import Paper7.GlobalParityPhysicalModulusFile
import Paper7.GlobalParityModulusCoins
import Paper7.NativeDfsFileSplit
import Paper7.GlobalParityModulusRequest

/-! Measure the original verifier and extract all field bytes on one original
bare file, comprising only the public input and its flat fair random bits. -/
namespace Paper7.GlobalParityBareModulusData
open GlobalParityExactDegree GlobalParitySelectedFour GlobalParityModulusSamples GlobalParityModulusSelection GlobalParityModulusCoins
open NormalBarrier.BinaryModulus NormalBarrier.BinaryModulus.Physical NormalBarrier.QuotientRecovery.BinaryBasis
open NativeDfsControl.Files NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical

def amount (c e : ℕ) (x : Input) := c*(x.1+1)^e
structure Tape (c e : ℕ) where
  x : Input
  raw : Fin (coins (amount c e x))→Bool
abbrev n (t : Tape c e) := amount c e t.x
abbrev words (t : Tape c e) : Draw (n t) := (unpack (n t) t.raw).1
abbrev samples (t : Tape c e) : Four (n t) := (unpack (n t) t.raw).2

def bytes (t : Tape c e) := List.ofFn t.raw
def bare (t : Tape c e) := NativeDfsControl.Files.pair (Fields.bits t.x) (bytes t)

theorem original_file (c e : ℕ) : Prints (@bare c e) (fun t=>Fields.bits t.x) := fst_ _ _
theorem random_file (c e : ℕ) : Prints (@bare c e) bytes := snd_ _ _

theorem measured (c e : ℕ) : Prints (@bare c e) (fun t=>tally (n t)) := by
  let ns:=fun t:Tape c e=>fun _:Fin 1=>t.x.1
  have fields (i:Fin 1) : Prints (@bare c e) (fun t=>tally (ns t i)) :=
    (original_file c e).length_.congr (fun t=>congrArg tally List.length_ofFn)
  exact (NativeDfsControl.Files.term (@bare c e) (by decide:1≤252) ns fields (GlobalParityTrialHeader.budget c e (.var 0))).congr
    (fun t=>congrArg tally (GlobalParityTrialHeader.budget_ c e (.var 0) (ns t)))

theorem count_file (c e : ℕ) : Prints (@bare c e) (fun t=>tally (trials (n t))) := by
  by_cases zero:c=0
  · subst c; exact (constant (@bare 0 e) []).congr (fun t=>by simp [n,amount,trials,tally])
  · exact ((measured c e).successor.tallyTimes 8).congr (fun t=>by rw [trials,if_neg (show n t≠0 from Nat.mul_ne_zero zero (pow_ne_zero _ (Nat.succ_ne_zero _)))])

theorem read_random (u:Fin k→Bool) (j:Fin k) : memory (List.ofFn u) j.val=u j := by
  have z:=memory_at (List.ofFn u) (⟨j.val,by simp⟩ : Fin (List.ofFn u).length)
  simpa only [List.get_eq_getElem,List.getElem_ofFn] using z

theorem candidate_data (t : Tape c e) (i:Fin (trials (n t))) :
    Encodes (memory (bytes t)) ((n t+1)*i.val) (coeffRow (words t i)) := by
  intro j
  have eq:=candidate_address (n t) i j
  rw [←eq.2,bytes,read_random,coeffRow,entry_packed]
  exact (eq.1 t.raw).symm.trans (GlobalParityRawSamples.bitEquiv.apply_symm_apply _).symm

def modulusWord (t : Tape c e) : Word := match GlobalParitySelectedFour.pick (words t) with
  | none => []
  | some v => RawTape.bits v

theorem selected_file (c e : ℕ) : Prints (@bare c e) modulusWord := by
  by_cases zero:c=0
  · subst c; apply (constant (@bare 0 e) [false]).congr; intro t
    have z:n t=0 := by simp [n,amount]
    simp [modulusWord,GlobalParitySelectedFour.pick,z,RawTape.zero_bits]
  · have pos (t:Tape c e) : 1<n t+1 := by have h:n t≠0:=Nat.mul_ne_zero zero (pow_ne_zero _ (Nat.succ_ne_zero _));omega
    apply (GlobalParityPhysicalModulusFile.printed (@bare c e) n (fun t=>trials (n t)) words bytes pos
      (measured c e).successor (count_file c e) (random_file c e) candidate_data).congr
    intro t;simp only [GlobalParityPhysicalModulusFile.output,modulusWord,GlobalParitySelectedFour.pick,if_neg (show n t≠0 by have:=pos t;omega)]
    cases (select (words t)).hit <;> rfl

def component (isMask : Bool) (i:Fin 4) (t:Tape c e) : Bits (n t+1) :=
  if isMask then (samples t i).2 else (samples t i).1

def start (isMask : Bool) (i:Fin 4) : Term 2 :=
  let w:Term 2:=.var 0;let r:Term 2:=.var 1
  ((r.times w).plus ((w.plus w).times (.constant i.val))).plus (if isMask then w else .constant 0)

theorem component_file (c e:ℕ) (isMask:Bool) (i:Fin 4) :
    Prints (@bare c e) (fun t=>List.ofFn (component isMask i t)) := by
  let ns:=fun t:Tape c e=>GlobalParityPhysicalModulusFile.dims (n t+1) (trials (n t))
  have fs (j:Fin 2) : Prints (@bare c e) (fun t=>tally (ns t j)) := by fin_cases j <;> first | exact (measured c e).successor | exact count_file c e
  have init:=frame (@bare c e) (by decide:2≤252) ns bytes fs (random_file c e)
  obtain ⟨D,o,f,C,d,clk,read_⟩:=PermissionExposedSliceFile.ordinary (.empty:Family 2) (by decide) (start isMask i) (.var 0)
  apply init.raw clk;intro t
  apply (read_ (ns t) (bytes t)).trans
  change view (memory (bytes t)) ((start isMask i).eval (ns t)) (n t+1)=_
  rw [view_ofFn];apply congrArg List.ofFn;funext j
  have pos : (start isMask i).eval (ns t) = trials (n t)*(n t+1)+pairWidth (n t)*i.val+(if isMask then n t+1 else 0) := by
    cases isMask <;>simp only [start,Term.times_value,Term.plus,Term.eval,Bin.eval,Bool.false_eq_true,ite_false,ite_true] <;>rfl
  rw [pos]
  cases isMask with
  | false =>
    simp only [Bool.false_eq_true,ite_false,Nat.add_zero,component]
    have ref:=point_address (n t) i j;rw [←ref.2,bytes,read_random];exact (ref.1 t.raw).symm
  | true =>
    simp only [ite_true,component]
    have ref:=mask_address (n t) i j;rw [←ref.2,bytes,read_random];exact (ref.1 t.raw).symm

def gate (t:Tape c e) := (GlobalParitySelectedFour.pick (words t)).isSome

theorem gate_file (c e:ℕ) : Prints (@bare c e) (fun t=>[gate t]) := by
  apply ((selected_file c e).ifEmpty (constant _ [false]) (constant _ [true])).congr
  intro t;unfold gate modulusWord;cases GlobalParitySelectedFour.pick (words t) <;>simp [RawTape.bits_length]

#print axioms selected_file
#print axioms component_file
#print axioms gate_file
end Paper7.GlobalParityBareModulusData

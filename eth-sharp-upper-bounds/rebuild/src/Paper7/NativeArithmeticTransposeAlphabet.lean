import Paper7.NativeArithmeticTransposeControl
import Paper7.WordMultiTapeCounterRawStream

/-! The original seven one-hot tracks are the scanner input. End of
file has seven zero tracks. The reserved blank constructor has no
occurrence in a written description. -/
namespace Paper7.NativeArithmeticFile.Transpose
open WordSimulation WordSimulation.MultiTape CounterCode NativeBoolean

def putSymbol : Option Symbol→Fin 7→Bool
  | none=>fun _=>false | some .blank=>fun _=>true | some s=>digits s
def readSymbol (v : Fin 7→Bool) : Option Symbol:=
  if v 0 && v 1 then some .blank else if v 0 then some .tick else if v 1 then some .divider else
  if v 2 then some (.literal false) else if v 3 then some (.literal true) else
  if v 4 then some (.finish .add) else if v 5 then some (.finish .sub) else if v 6 then some (.finish .mul) else none
def alphabet : Streaming.Alphabet (Option Symbol) 7:=⟨putSymbol,readSymbol,by
  intro x;cases x with
  | none=>rfl
  | some s=>cases s with | tick|divider|blank=>rfl | literal b=>cases b <;> rfl | finish k=>cases k <;> rfl⟩

theorem put_real {s : Symbol} (p : s≠.blank) : alphabet.put (some s)=digits s:=by
  cases s with | tick|divider|literal _|finish _=>rfl | blank=>exact (p rfl).elim
theorem body_real (ps : List Op) : Symbol.blank∉NativeBoolean.file ps:=by
  simp only [NativeBoolean.file,List.mem_flatMap,not_exists]
  intro p
  cases p with
  | constant b=>simp [NativeBoolean.record]
  | add x y|sub x y|mul x y=>simp [NativeBoolean.record,binaryRecord]
theorem written_real (D : Description) : Symbol.blank∉D.write:=by
  simp [Description.write,numeral,body_real]
theorem original_tracks (D : Description) (z : ℤ) :
    alphabet.put (Fold.disk D.write z)=digits (Streaming.sym .blank D.write z):=by
  unfold Fold.disk Streaming.sym
  by_cases h:z<0
  · rw [if_pos h,if_pos h];rfl
  · rw [if_neg h,if_neg h]
    cases e:D.write[z.toNat]? with
    | none=>rfl
    | some s=>
      apply put_real
      intro eq;subst s
      exact written_real D (List.mem_of_getElem? e)

def symbols : List Symbol:=[.tick,.divider,.literal false,.literal true,.finish .add,.finish .sub,.finish .mul,.blank]
def controlBits (f : Symbol→Stmt Z k):=Nat.clog 2 ((symbols.map (fun s=>(f s).size)).sum+1)
theorem control_fits (f : Symbol→Stmt Z k) (s : Symbol) : (f s).size<2^controlBits f:=by
  have hs : s∈symbols:=by cases s with | tick|divider|blank=>decide | literal b=>cases b <;> decide | finish k=>cases k <;> decide
  have hit : (f s).size∈symbols.map (fun s=>(f s).size):=List.mem_map.mpr ⟨s,hs,rfl⟩
  exact (Nat.lt_succ_of_le (List.single_le_sum (fun n _=>Nat.zero_le n) _ hit)).trans_le (Nat.le_pow_clog (by decide) _)

def physicalBit (b : Bool) (j : Fin 7):=(j==0) && b
theorem bit_blank : physicalBit false=fun _=>false:=by funext j;simp [physicalBit]
theorem bit_read (b : Bool) : physicalBit b 0=b:=by simp [physicalBit]

end Paper7.NativeArithmeticFile.Transpose
#print axioms Paper7.NativeArithmeticFile.Transpose.original_tracks

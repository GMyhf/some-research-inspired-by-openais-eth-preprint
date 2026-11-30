import Paper7.QuadraticVerifierPhysicalWalshRun
import Paper7.QuadraticVerifierPhysicalGaussian

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter

def value (m : ℤ→Bool) (base full : ℕ):ℤ:=
  (if m (slot base full full) then -1 else 1)*magnitude (full+1) (fun j=>m (room base full full+j:ℕ))

theorem final_value (m : ℤ→Bool) (base full : ℕ) (z : F × Power) (fit:limited z.2 full) (stored:Final m base full z):
    value m base full=QuadraticVerifier.phase z.1*amount z.2:=by
  have eq_:magnitude (full+1) (fun j=>m (room base full full+j:ℕ))=amount z.2:=by
    rw [←magnitude_digits z.2 full fit];unfold magnitude
    apply Finset.sum_congr rfl;intro i _;dsimp only;rw [(stored.bits _ i.isLt).2]
  unfold value;rw [stored.sign,eq_]
  rcases field_zero_or_one z.1 with bit|bit <;>simp [Tape.bit,QuadraticVerifier.phase,bit]

theorem exact_value (A F : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (q : Poly n) (fv:F.eval v=n)
    (src:Stored old (A.eval v+polyCells n) (A.eval v) q):
    value (rows 0 old ((program A F).rows v)) (A.eval v) n=gap q:=by
  have out:=(program_value A F v old q fv src).1
  have far:=conclude_limit n q (some 0) 0 (by simp [limited])
  have bits:=final_value _ _ _ _ (by simpa only [Nat.zero_add] using far) out
  rw [conclude_value] at bits;simpa [amount] using bits

theorem original_row (q : Poly n):Stored (NativeBinary.memory (Tape.encode q)) (polyCells n) 0 q:=by
  intro j hj;have bit:=original_bit [q] 0 (by simp) j hj
  simpa only [raw,List.flatMap_cons,List.flatMap_nil,List.append_nil,Nat.zero_mul,Nat.zero_add,entry,
    List.getElem?_cons_zero,Option.getD_some] using And.intro hj bit

def device:Family 1:=program (.constant 0) (.var 0)
def outputPort (G : Family k):=((RecordSource.Physical.Producer.rear (k+G.recordPrinter.scratch)).slot 3)
def Observed (G : Family k) (v : Fin k→ℕ) (old : ℤ→Bool) (t : ℕ) (readout : (ℤ→Bool)→ℤ) (answer : ℤ):Prop:=
  let R:=run G.machine (G.boot v old) t
  G.machine.table[code (read R)]=none ∧ readout (fun z=>R.tape (outputPort G) z 0)=answer

theorem measured (G : Family k):∃C d : ℕ,∀(v : Fin k→ℕ) (n : ℕ),(∀i,v i≤n)→∀(old : ℤ→Bool) (f : (ℤ→Bool)→ℤ),
    ∃t,t≤C*(n+1)^d ∧ Observed G v old t f (f (rows 0 old (G.rows v))):=by
  obtain ⟨C,d,M⟩:=G.physical
  refine ⟨C,d,?_⟩;intro v n small old f
  obtain ⟨t,fee,bits,halted⟩:=M v n small old
  exact ⟨t,fee,halted,congrArg f (funext bits)⟩

theorem actual:∃C d : ℕ,∀(n : ℕ) (q : Poly n),∃t,t≤C*(n+1)^d ∧
    Observed device (fun _=>n) (NativeBinary.memory (Tape.encode q)) t (fun m=>value m 0 n) (gap q):=by
  obtain ⟨C,d,M⟩:=measured device
  refine ⟨C,d,?_⟩;intro n q;let v:Fin 1→ℕ:=fun _=>n;let old:=NativeBinary.memory (Tape.encode q)
  obtain ⟨t,fee,result⟩:=M v n (fun _=>le_rfl) old (fun m=>value m 0 n)
  have signed:=exact_value (.constant 0 : Term 1) (.var 0) v old q rfl (by simpa only [Term.eval,Nat.zero_add] using original_row q)
  change value (rows 0 old (device.rows v)) 0 n=gap q at signed
  change Observed device v old t (fun m=>value m 0 n) (value (rows 0 old (device.rows v)) 0 n) at result
  rw [signed] at result;exact ⟨t,fee,result⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.actual


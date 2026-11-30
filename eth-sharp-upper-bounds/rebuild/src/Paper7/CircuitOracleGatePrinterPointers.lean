import Paper7.CircuitOracleGatePrinterField
import Paper7.CircuitOracleGatePrinterBytes

/-! A fixed loop physically writes the tag and full address of every
free input in order, then emits the actual selected gate address. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def advance : Stmt Bool 10 := .seq (.emit true) (.seq fixedField (.seq (.inc 6) (.dec 8)))
def table : Stmt Bool 10 := .loop 8 advance
def allWires : Stmt Bool 10 := .seq table fixedField

theorem next (j B h : ℕ) (out : Word) (cap : j<2^B) :
    ∃t≤1+(fieldFee j B+(1+1)),Does advance (slot j B (h+1) out) t
      (slot (j+1) B h (out++wire B j)) := by
  let u := out++[true]
  let v := u++CircuitEncoding.Code.field B j
  have T : Does (.emit true) (slot j B (h+1) out) 1 (slot j B (h+1) u) := Does.emit ..
  obtain ⟨t,limit,F⟩ := rendered j B (h+1) u cap
  let s := slot j B (h+1) v
  let a := s.set 6 (s.reg 6+1)
  have I : Does (.inc 6) s 1 a := Does.inc ..
  have D : Does (.dec 8) a 1 (a.set 8 (a.reg 8-1)) := Does.dec ..
  have eq : a.set 8 (a.reg 8-1)=slot (j+1) B h (out++wire B j) := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [a,s,slot,Store.set,update]
    · simp [a,s,v,u,slot,Store.set,wire,List.append_assoc]
  rw [eq] at D
  exact ⟨_,by omega,Does.seq T (Does.seq F (Does.seq I D))⟩

theorem field_mono (v w b B : ℕ) (small : v≤w) (width : b≤B) : fieldFee v b≤fieldFee w B := by
  unfold fieldFee BinaryCounter.digitFee
  gcongr

theorem all (w B j h : ℕ) (out : Word) (remaining : j+h=w) (cap : w<2^B) :
    ∃t≤(fieldFee w B+4)*h+1,Does table (slot j B h out) t
      (slot w B 0 (out++pointers B j h)) := by
  induction h generalizing j out with
  | zero=>
    simp only [Nat.add_zero] at remaining
    subst j
    exact ⟨1,by simp,by simpa [table,pointers_zero] using (Does.stop (i:=(8:Fin 10)) (a:=advance) (s:=slot w B 0 out) rfl)⟩
  | succ h ih=>
    obtain ⟨u,le,P⟩ := next j B h out (by omega)
    obtain ⟨t,lt,H⟩ := ih (j+1) (out++wire B j) (by omega)
    have mono := field_mono j w B B (by omega) le_rfl
    refine ⟨1+u+t,by rw [Nat.mul_succ];omega,?_⟩
    have path := Does.again (show (slot j B (h+1) out).reg 8≠0 from Nat.succ_ne_zero _) P H
    simpa only [table,pointers_succ,List.append_assoc] using path

theorem finished (w B : ℕ) (out : Word) (cap : w<2^B) :
    ∃t≤((fieldFee w B+4)*w+1)+fieldFee w B,Does allWires (slot 0 B w out) t
      (slot w B 0 (out++(pointers B 0 w++CircuitEncoding.Code.field B w))) := by
  obtain ⟨t,le,R⟩ := all w B 0 w out (by omega) cap
  obtain ⟨u,lu,F⟩ := rendered w B 0 (out++pointers B 0 w) cap
  exact ⟨_,Nat.add_le_add le lu,by simpa only [List.append_assoc] using Does.seq R F⟩

end Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.GatePrinter.finished

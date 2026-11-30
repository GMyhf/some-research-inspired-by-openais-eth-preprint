import Paper7.FinitePrecisionSerialMultiply
import Paper7.FinitePrecisionUniversalOpcodes

/-! Public gate numbers on actual sequential tapes. The schoolbook
multiplier executes 2w squared ripple columns and w digit tests.
All fixed-width additions use the same verified one-column transition. -/

namespace Paper7.UniversalGenerator
open UniversalCodec BitStream
variable {s n:ℕ}

def tapeNumber (s:ℕ) {n:ℕ} : Code s n→ProductRun
  | .inl b=>⟨low (width s) (if b then 1 else 0) [],0,0⟩
  | .inr (.inl i)=>
    let w:=width s
    let p:=runRipple w (low w 2 []) (low w i.val []) false []
    ⟨p.tape,p.writes,0⟩
  | .inr (.inr (i,j))=>
    let w:=width s
    let p:=times w w (low w i.val []) (low w s [])
    let a:=runRipple w (low w 2 []) (low w s []) false []
    let b:=runRipple w p.tape (low w j.val []) false []
    let c:=runRipple w a.tape b.tape false []
    ⟨c.tape,p.columns+a.writes+b.writes+c.writes,p.tests⟩

theorem size_fits (s:ℕ):s<2^(width s):=by
  have h:=Nat.le_pow_clog (b:=2) (by decide) (2+s+s^2)
  change s<2^(Nat.clog 2 (2+s+s^2));omega

theorem taped (s n:ℕ) (g:Code s n) : (tapeNumber s g).tape=low (width s) (number g) [] ∧
    (tapeNumber s g).columns≤2*width s*width s+3*width s ∧ (tapeNumber s g).tests≤width s := by
  rcases g with b|(i|⟨i,j⟩)
  · simp [tapeNumber,number]
  · simp [tapeNumber,number,indexed_add,digit]
    omega
  · simp [tapeNumber,number,times_low _ _ _ _ (size_fits s),indexed_add,digit,Nat.add_assoc]
    omega

def tapeTest (g:Code s n) : BooleanExpressions.Expr (UniversalRow.Input s n)×ℕ:=
  readTest (width s) Sum.inl (tapeNumber s g).tape.reverse

theorem tape_spec (g:Code s n) : tapeTest g=numericTest (width s) Sum.inl (number g) := by
  rw [tapeTest,(taped s n g).1];rfl

theorem all_columns (s n:ℕ) :
    ((UniversalRow.codes s n).map (fun g=>(tapeNumber s g).columns)).sum≤
       (2+s+n^2)*(2*width s*width s+3*width s) := by
  rw [←UniversalRow.codes_length]
  exact UniversalRow.map_sum_le _ _ _ (fun g _=>(taped s n g).2.1)

#print axioms taped
#print axioms tape_spec
#print axioms all_columns
end Paper7.UniversalGenerator

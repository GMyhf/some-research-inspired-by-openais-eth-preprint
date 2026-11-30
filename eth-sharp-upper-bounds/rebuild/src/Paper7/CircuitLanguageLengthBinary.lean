import Paper7.CircuitLanguagePhysicalSilent
import Paper7.CircuitOracleGatePrinterCost
import Paper7.CircuitOracleCountInitialize

/-! Print the unsigned canonical binary expansion of the length of an
arbitrary source word. Zero is the one-bit numeral zero. The width is
measured internally before the most-significant-bit-first pass. -/
namespace Paper7.CircuitLanguages.Preparation.BinaryLength
open Relativized Counter CountBank WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt ReductionLanguages

def digits (n : ℕ) := CircuitEncoding.Code.field (Fields.width n) n
def natInput (n : ℕ) := Fields.word (digits n)
def bare : Stmt Bool 10 := .seq (Silent.code DynamicHeader.measureAll) BinaryCounter.printDigits
def price (n : ℕ) := DynamicHeader.measureFee n+((1+BinaryCounter.digitFee n (Fields.width n))*Fields.width n+1)

theorem printed (n : ℕ) (out : Word) : ∃t≤price n,Does bare (GatePrinter.slot n 0 0 out) t
    (GatePrinter.slot n 0 0 (out++digits n)) := by
  let s := GatePrinter.slot n 0 0 []
  let W := Fields.width n
  obtain ⟨t,le,M⟩ := DynamicHeader.width_field s []
  have silent := Silent.same M out
  have clean : Does (Silent.code DynamicHeader.measureAll) (GatePrinter.slot n 0 0 out) t
      (BinaryCounter.stage s 0 W 0 0 out) := by
    change Does _ (BinaryCounter.stage s 0 0 0 0 out) t (BinaryCounter.stage s 0 W 0 0 out) at silent
    rw [show BinaryCounter.stage s 0 0 0 0 out=GatePrinter.slot n 0 0 out from GatePrinter.scratch ..] at silent
    exact silent
  obtain ⟨u,lu,D⟩ := BinaryCounter.emitted_all s W out
  change u≤(1+BinaryCounter.digitFee n W)*W+1 at lu
  change Does BinaryCounter.printDigits _ u (BinaryCounter.stage s 0 0 0 0 (out++BinaryCounter.serial n W)) at D
  rw [BinaryCounter.field n W (Fields.width_pos n)] at D
  change Does _ _ u (BinaryCounter.stage (GatePrinter.slot n 0 0 []) 0 0 0 0 (out++digits n)) at D
  rw [GatePrinter.scratch] at D
  exact ⟨_,Nat.add_le_add le lu,Does.seq clean D⟩

def load : Stmt Bool 13 := .seq (copyAdd 11 6 5) (lift bare)
def program : Piece 13 := measureInput.thenDo (.arith load)
def time (n : ℕ) := 2*n+1+1+(7*n+2+price n)
def full (n : ℕ) := time n+(n+1)+4

theorem computed (x : Input) (A : Word→Bool) :
    ∃d : Data 13,Runs program x A Data.empty d (time x.1) ∧ d.word=digits x.1 := by
  let n:=x.1
  let s:=bank n 0 0 (empty [])
  have C := Stmt.copied s (11:Fin 13) 6 5 (by decide) (by decide) (by decide) (show s.reg 5=0 from rfl)
  have eq : s.set 6 (s.reg 6+s.reg 11)=bank n 0 0 (GatePrinter.slot n 0 0 []) := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [s,bank,outer,empty,Placement.fill,layout,GatePrinter.slot,
      WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    · rfl
  rw [eq] at C
  obtain ⟨t,le,P⟩ := printed n []
  refine ⟨_,run_more (run_join (raw_length x A) (run_arith x A 0 (Does.seq C (placed P n 0 0)))) ?_,rfl⟩
  change 2*n+1+1+(7*n+2+t)≤time n
  unfold time;omega

theorem physical : PrintsWithin (warm program) (port 13) (fun x=>natInput x.1) full := by
  apply compiled_print program _ time (fun n=>n+1)
  · intro x
    obtain ⟨d,R,w⟩:=computed x (fun _=>false)
    exact ⟨d,R,w.trans (Fields.bits_word _).symm⟩
  · intro x
    change (CircuitEncoding.Code.field (Fields.width x.1) x.1).length≤_
    rw [CircuitEncoding.Code.field_length]
    exact Nat.add_le_add_right (Nat.log2_le_self _) _

theorem polynomial : PolyBound full := by
  have N := PolyBound.identity
  have W : PolyBound Fields.width := (N.add (PolyBound.constant 1)).dominated (fun n=>Nat.add_le_add_right (Nat.log2_le_self n) 1)
  have D : PolyBound (fun n=>BinaryCounter.digitFee n (Fields.width n)) :=
    (((PolyBound.constant 1).add ((((PolyBound.constant 7).mul N).add (PolyBound.constant 2)).add
      (((PolyBound.constant 7).mul W).add (PolyBound.constant 2))))).add
      ((((((PolyBound.constant 8).mul N).add (PolyBound.constant 8)).mul W).add (PolyBound.constant 1)).add
        (((PolyBound.constant 10).mul N).add (PolyBound.constant 10)))
  have M : PolyBound DynamicHeader.measureFee := by
    unfold DynamicHeader.measureFee
    repeat' first | exact N | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul
  have P : PolyBound price := M.add ((((PolyBound.constant 1).add D).mul W).add (PolyBound.constant 1))
  have T : PolyBound time := (((((PolyBound.constant 2).mul N).add (PolyBound.constant 1)).add (PolyBound.constant 1))).add
    ((((PolyBound.constant 7).mul N).add (PolyBound.constant 2)).add P)
  exact (T.add (N.add (PolyBound.constant 1))).add (PolyBound.constant 4)

end Paper7.CircuitLanguages.Preparation.BinaryLength
#print axioms Paper7.CircuitLanguages.Preparation.BinaryLength.physical

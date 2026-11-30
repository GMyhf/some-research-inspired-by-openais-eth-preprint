import Paper7.CircuitOracleWidthPrinterPhysical
import Paper7.CircuitOracleCountFee

/-! Convert a raw source row of length n into an actual word of
length (n+c+2)^2. This intermediate printer is polynomial and feeds
the given binary width program through the verified length compiler. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ThinInput
open CountBank Preparation ReductionLanguages WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def base (n c : ℕ) := n+c+2
def square (n c : ℕ) := (base n c)^2
def word (n c : ℕ) := Fields.word (List.replicate (square n c) false)
def seed (c : ℕ) : Stmt Bool 13 := (copyAdd 11 0 5).seq ((add 0 (c+2)).seq (.inc 6))
def code (c : ℕ) : Piece 13 := measureInput.thenDo (.arith ((seed c).seq (lift (Padding.timed 2))))
def cost (n c : ℕ) := 2*n+1+1+((7*n+2+(c+2+1+1))+Padding.clockCost (n+c) 2)
def full (c n : ℕ) := cost n c+square n c+4

theorem seeded (n c : ℕ) : Does (seed c) (bank n 0 0 (empty [])) (7*n+2+(c+2+1+1))
    (bank n 0 0 (PowerCounter.frame (Padding.plain (base n c) 0 []) (base n c) 1 0)) := by
  let s:=bank n 0 0 (empty [])
  let q:=s.set 0 (s.reg 0+s.reg 11)
  let v:=q.set 0 (q.reg 0+(c+2))
  have C:=Stmt.copied s (11:Fin 13) 0 5 (by decide) (by decide) (by decide) (show s.reg 5=0 from rfl)
  have A:=added q (0:Fin 13) (c+2)
  have I : Does (.inc 6) v 1 (v.set 6 (v.reg 6+1)) := Does.inc ..
  have eq : v.set 6 (v.reg 6+1)=bank n 0 0 (PowerCounter.frame (Padding.plain (base n c) 0 []) (base n c) 1 0) := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [v,q,s,bank,outer,empty,Placement.fill,layout,Padding.plain,PowerCounter.frame,
        WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update,base,Nat.add_assoc]
    · rfl
  rw [eq] at I
  exact Does.seq C (Does.seq A I)

theorem rows (x : Input) (A : Word→Bool) (c : ℕ) :
    ∃d : Data 13,Runs (code c) x A Data.empty d (cost x.1 c) ∧ d.word=List.replicate (square x.1 c) false := by
  have routine:=Does.seq (seeded x.1 c) (placed (Padding.printed_clock (x.1+c) 0 2 []) x.1 0 0)
  exact ⟨_,run_join (raw_length x A) (run_arith x A 0 routine),rfl⟩

theorem written (c : ℕ) : PrintsWithin (warm (code c)) (port 13) (fun x=>word x.1 c) (full c) := by
  apply compiled_print (code c) _ (fun n=>cost n c) (fun n=>square n c)
  · intro x;obtain ⟨d,C,o⟩:=rows x (fun _=>false) c
    exact ⟨d,C,o.trans (Fields.bits_word _).symm⟩
  · intro x;exact (List.length_replicate ..).le

theorem poly (c : ℕ) : PolyBound (full c) := by
  have N:=PolyBound.identity
  have b : PolyBound (fun n=>base n c) := (N.add (PolyBound.constant c)).add (PolyBound.constant 2)
  have sq : PolyBound (fun n=>square n c) := b.pow 2
  have clock : PolyBound (fun n=>PowerCounter.clock (base n c) 2) := by
    apply (((PolyBound.constant (2+1)).mul (((PolyBound.constant 10).mul b).add (PolyBound.constant 6))).mul (b.pow 2)).dominated
    intro n
    exact PowerCounter.clock_bound (base n c) 2 (by unfold base;omega)
  have printed : PolyBound (fun n=>Padding.clockCost (n+c) 2) :=
    clock.add (((PolyBound.constant 3).mul sq).add (PolyBound.constant 1))
  change PolyBound (fun n=>2*n+1+1+((7*n+2+(c+2+1+1))+Padding.clockCost (n+c) 2)+square n c+4)
  repeat' first | exact N | exact sq | exact printed | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul

end Paper7.CircuitLanguages.Relativized.Counter.ThinInput
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ThinInput.written

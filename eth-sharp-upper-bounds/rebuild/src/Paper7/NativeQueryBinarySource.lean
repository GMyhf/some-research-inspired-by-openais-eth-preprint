import Paper7.NativeQueryStreamPhysical
import Paper7.WordMultiTapeReplayConfig

/-! The entire measured query-printer source is one standard binary
word. Its seven fields include the real reserved terminal token. -/
namespace Paper7.NativeBoolean.QueryStream
open WordSimulation WordSimulation.MultiTape CounterCode Stmt Emitter
open NativeArithmeticFile.Transpose (controlBits alphabet)

def rawControl (H T : Printer Symbol 5):=
  (Fold.Replay.start (controlBits (measure (scratch H T))) (controlBits (generate H T))
    (5+scratch H T) alphabet []).register

def sourceTape (H T : Printer Symbol 5):=Fold.Replay.focus (5+scratch H T)
def binarySource (v : Fin 4→ℕ) (pre : List Bool):=
  FlattenedInput.encode (fun x=>alphabet.put (some x)) (sourceFile v pre)

theorem raw_boot (H T : Printer Symbol 5) (v : Fin 4→ℕ) (pre : List Bool) :
    boot H T v pre=FlattenedInput.config (rawControl H T) (sourceTape H T) alphabet.put (sourceFile v pre):=
  Fold.Replay.raw_config ..

theorem source_bounds (v : Fin 4→ℕ) (pre : List Bool) : ∀i,dimensions v pre i≤(sourceFile v pre).length:=by
  intro i
  rw [source_length]
  refine Fin.lastCases ?_ (fun j=>?_) i
  · change pre.length≤_
    omega
  · simp only [dimensions,extend,Fin.lastCases_castSucc]
    fin_cases j <;>dsimp <;>omega

theorem binary_length (v : Fin 4→ℕ) (pre : List Bool) :
    (binarySource v pre).1=(sourceFile v pre).length*7:=rfl

theorem binary_clock (H T : Printer Symbol 5) : ∃C e : ℕ,∀(v : Fin 4→ℕ) (pre : List Bool),
    ∃t,t≤C*((binarySource v pre).1+1)^e ∧ Produced H T v pre t:=by
  obtain ⟨C,e,physical⟩:=uniform H T
  refine ⟨C,e,?_⟩
  intro v pre
  obtain ⟨t,ht,done_⟩:=physical v pre (sourceFile v pre).length (source_bounds v pre)
  have size : (sourceFile v pre).length+1≤(binarySource v pre).1+1:=by rw [binary_length];omega
  exact ⟨t,ht.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left size e)),done_⟩

#print axioms raw_boot
#print axioms binary_clock
end Paper7.NativeBoolean.QueryStream

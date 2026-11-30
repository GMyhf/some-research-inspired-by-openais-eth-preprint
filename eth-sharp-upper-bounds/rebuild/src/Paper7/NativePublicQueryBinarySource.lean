import Paper7.NativePublicQueryPhysical
import Paper7.WordMultiTapeReplayConfig

/-! The entire measured query-printer source is one standard binary
word. Its seven fields include the real reserved terminal token. -/
namespace Paper7.NativeBoolean.ParameterStream
open WordSimulation WordSimulation.MultiTape CounterCode Stmt Emitter
open RawFamily (bits)

def rawControl (H T : Printer Symbol (k+1)) (hk:k≤123):=
  (Fold.Replay.start (bits (measure (k:=k) (scratch H T))) (bits (generate H T))
    (k+1+scratch H T) (alphabet (by omega:k+1≤124)) []).register

def sourceTape (H T : Printer Symbol (k+1)):=Fold.Replay.focus (k+1+scratch H T)
def binarySource (hk:k≤123) (v : Fin k→ℕ) (pre : List Bool):=
  FlattenedInput.encode (fun x=>(alphabet (by omega:k+1≤124)).put (some x)) (sourceFile v pre)

theorem raw_boot (H T : Printer Symbol (k+1)) (hk:k≤123) (v : Fin k→ℕ) (pre : List Bool) :
    boot H T hk v pre=FlattenedInput.config (rawControl H T hk) (sourceTape H T) (alphabet (by omega:k+1≤124)).put (sourceFile v pre):=
  Fold.Replay.raw_config ..

theorem binary_length (hk:k≤123) (v : Fin k→ℕ) (pre : List Bool) :
    (binarySource hk v pre).1=(sourceFile v pre).length*7:=rfl

theorem binary_clock (H T : Printer Symbol (k+1)) (hk:k≤123) : ∃C e : ℕ,∀(v : Fin k→ℕ) (pre : List Bool),
    ∃t,t≤C*((binarySource hk v pre).1+1)^e ∧ Produced H T hk v pre t:=by
  obtain ⟨C,e,physical⟩:=uniform H T hk
  refine ⟨C,e,?_⟩
  intro v pre
  obtain ⟨t,ht,done_⟩:=physical v pre
  have size : (sourceFile v pre).length+1≤(binarySource hk v pre).1+1:=by rw [binary_length];omega
  exact ⟨t,ht.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left size e)),done_⟩

#print axioms raw_boot
#print axioms binary_clock
end Paper7.NativeBoolean.ParameterStream

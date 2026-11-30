import Paper7.NativeBooleanQueryGuard

/-! A fixed deterministic candidate performs the actual clocked
raw-machine simulation only after proving every source address bounded. -/
namespace Paper7.NativeBoolean.BinaryVerifier
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter ScatteredInput UniformTableau
open CircuitLanguages.Preparation ResidueVerdict BooleanTree BinaryQuery

def lanes (package choice : Fin k) (L : ℕ) (i : Fin k) (h : Fin 9) : Option (ScatteredInput.Field ℕ):=
  if i=package then if h.val<7 then some ⟨7*L+1,L,7,h.val⟩ else none
  else if i=choice ∧ h=0 then some ⟨14*L+1,7*L+1,1,0⟩ else none

theorem fields_value (package choice : Fin k) (L : Term d) (v : Fin d→ℕ) :
    evaluated (fields package choice L) v=lanes package choice (L.eval v):=by
  funext i h
  simp only [evaluated,fields,lanes]
  split
  · split
    · simp only [Option.map_some,ScatteredInput.Field.values,(sizes L v).2.1]
    · rfl
  · split
    · simp only [Option.map_some,ScatteredInput.Field.values,(sizes L v).2.2.1,(sizes L v).2.2.2.1]
    · rfl

def clock (C e : ℕ) (N : Term d):=(Term.constant C).times (Fixed.power (next N) e)
theorem clock_value (C e : ℕ) (N : Term d) (v : Fin d→ℕ) :
    (clock C e N).eval v=C*(N.eval v+1)^e:=by rw [clock,Term.times_value,Fixed.power_value];rfl

def observed (M : Machine q k 9) (ctrl : Fin q→Bool) (package choice output : Fin k)
    (C e N L : ℕ) (raw : ℤ→Bool):Bool:=
  (MultiTape.run M (state ctrl (lanes package choice L) raw) (C*(N+1)^e)).tape output 0 0

def simulate (M : Machine q k 9) (ctrl : Fin q→Bool) (package choice output : Fin k)
    (C e : ℕ) (N L b : Term d):Family d:=
  ScatteredInput.code M ctrl (fields package choice L) N (clock C e N) b output 0

def candidate (M : Machine q k 9) (ctrl : Fin q→Bool) (package choice output : Fin k)
    (C e : ℕ) (N L n b : Term d):Family d:=
  .branch N (totalSize L)
    (.branch ((next n).minus L) (.constant 0)
      (both b ((guard L n).source b) (simulate M ctrl package choice output C e N L (next b)))
      (put b false)) (put b false)

def flag (M : Machine q k 9) (ctrl : Fin q→Bool) (package choice output : Fin k)
    (C e N L n : ℕ) (raw : ℤ→Bool):Bool:=
  if N=21*L+2 ∧ n<L then
    BinaryQuery.flag raw L n && observed M ctrl package choice output C e N L raw else false

theorem tested (M : Machine q k 9) (ctrl : Fin q→Bool) (package choice output : Fin k)
    (C e : ℕ) (N L n b : Term d) (v : Fin d→ℕ) (raw : ℤ→Bool) (room : N.eval v≤b.eval v) :
    Works (N.eval v) (candidate M ctrl package choice output C e N L n b) b v raw
      (flag M ctrl package choice output C e (N.eval v) (L.eval v) (n.eval v) raw):=by
  have total : (totalSize L).eval v=21*L.eval v+2:=(sizes L v).2.2.2.2
  have next_ : ((next n).minus L).eval v=0 ↔ n.eval v<L.eval v:=by
    change n.eval v+1-L.eval v=0 ↔ _
    omega
  have zero : (Term.constant 0 : Term d).eval v=0:=rfl
  by_cases len:N.eval v=21*L.eval v+2
  · have length_ : (totalSize L).eval v≤N.eval v:=by rw [total,len]
    by_cases small:n.eval v<L.eval v
    · have check:=formula (N.eval v) (guard L n) b v raw (guard_safe L n v (N.eval v) length_ small) room
      rw [guarded] at check
      have machine_:=ScatteredInput.computed M ctrl (fields package choice L) N (clock C e N) (next b) v
        (bounded package choice L v (N.eval v) length_) raw output 0
        (show N.eval v≤(next b).eval v from room.trans (Nat.le_add_right ..))
      rw [fields_value,clock_value] at machine_
      have both_:=conjunction (N.eval v) b v raw room _ _ _ _ check machine_
      intro m data
      simpa only [candidate,Family.rows,total,zero,if_pos len,if_pos (next_.mpr small),flag,
        if_pos (And.intro len small),observed] using both_ m data
    · have no : ¬(N.eval v=21*L.eval v+2 ∧ n.eval v<L.eval v):=fun h=>small h.2
      intro m data
      simpa only [candidate,Family.rows,total,zero,if_pos len,if_neg (fun h=>small (next_.mp h)),flag,
        if_neg no] using constant (N.eval v) b v raw false m data
  · have no : ¬(N.eval v=21*L.eval v+2 ∧ n.eval v<L.eval v):=fun h=>len h.1
    intro m data
    simpa only [candidate,Family.rows,total,zero,if_neg len,flag,if_neg no] using
      constant (N.eval v) b v raw false m data

#print axioms tested
end Paper7.NativeBoolean.BinaryVerifier

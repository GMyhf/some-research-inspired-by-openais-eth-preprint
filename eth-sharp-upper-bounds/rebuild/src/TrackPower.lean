import TrackDigit
import Paper7.NativeBinarySubtractTemplate
import Paper7.NativeDfsComparedFields
import Paper7.NativeDfsFileSplit

namespace SharpETH.Compact.ActualTrack
open Paper7 NativeBinary
open NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def four : Term 1 := three.plus w
def subKernel : Family 1 := subTemplate w (.constant 0) w two four

theorem prints_word_sub : Prints Job.src (fun j=>encode j.p (j.x-j.y)) := by
  obtain ⟨D,o,f,A,e,clk,result⟩ :=
    PermissionExposedSliceFile.ordinary subKernel (by decide:1≤252) three w
  let dims := fun j : Job => (fun _ : Fin 1 => j.p)
  have ticks (i : Fin 1) : Prints Job.src (fun j => tally (dims j i)) := (copy Job.src).first
  have data : Prints Job.src Job.pay := (copy Job.src).second
  have request := frame Job.src (by decide:1≤252) dims Job.pay ticks data
  apply request.raw clk
  intro j
  have h := result (dims j) j.pay
  have u := view_split _ 0 (encode j.p j.x) (encode j.p j.y) (memory_view j.pay)
  rw [encode_length,encode_length,Nat.zero_add] at u
  rw [subKernel,sub_template] at h
  apply h.trans
  change view (rows 0 (memory j.pay) (subRows j.p 0 j.p (j.p+j.p) (j.p+j.p+j.p+j.p)))
    (j.p+j.p+j.p) j.p = _
  rw [sub_value _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) j.y.val_lt u.1 u.2,encode_sub]

theorem subtract {α : Type} {src : α → W} {p : α → Nat}
    {x y : (a : α) → Coeff (p a)}
    (px : Prints src (fun a=>tally (p a)))
    (xx : Prints src (fun a=>encode (p a) (x a)))
    (yy : Prints src (fun a=>encode (p a) (y a))) :
    Prints src (fun a=>encode (p a) (x a-y a)) :=
  (px.both (xx.append yy)).then_ (prints_word_sub.reindex
    (fun a : α => Job.mk (p a) (x a) (y a)))

theorem prints_one {α : Type} {src : α → W} {p : α → Nat}
    (pword : Prints src (fun a=>tally (p a))) :
    Prints src (fun a=>encode (p a) (1 : Coeff (p a))) := by
  have rest := (pword.both (constant src [true])).then_ (difference
    (fun a : α => tally (p a)) (fun _=>[true]))
  have zeros := rest.then_ (substitute _ (fun _=>[false]))
  apply (pword.ifEmpty (constant src []) (zeros.tag true)).congr
  intro a
  cases h : p a with
  | zero => rfl
  | succ k =>
    have one : encode (k+1) 1 = BitStream.low (k+1) 1 [] := by
      simpa only [Nat.cast_one] using encode_cast (k+1) 1
    rw [one]
    simp [tally,← List.map_eq_flatMap,BitStream.low,low_zero]

/-- The next p-bit quadratic-basis power; no integer-sized y(y-1) word
or a supplied precomputed next power is used. -/
theorem prints_power_step :
    Prints (fun j : Job=>j.src)
      (fun j=>encode j.p (j.x*(j.x-1)*j.y)) := by
  let s := copy Job.src
  have fields := split
  have p := s.first
  have x := fields.first
  have y := fields.second
  exact operation true p (operation true p x (subtract p x (prints_one p))) y
where
  split : Prints Job.src (fun j=>pair (encode j.p j.x) (encode j.p j.y)) := by
    let s := copy Job.src
    exact (s.first.both s.second).then_ (splitAt_ (fun j : Job => encode j.p j.x)
      (fun j=>encode j.p j.y) (fun j=>tally j.p) (by intro j; simp [tally,encode_length]))

#print axioms prints_word_sub
#print axioms prints_one
#print axioms prints_power_step
end SharpETH.Compact.ActualTrack

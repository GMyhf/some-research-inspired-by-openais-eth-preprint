import Paper7.NativeBooleanArithmetic

/-! All input slots are fan-out copies of the supplied Boolean literals.
Every computed coordinate has an empty quotient-phase list in the
native private grammar, including all shared arithmetic intermediates. -/

namespace Paper7.NativeBoolean

open WordSimulation.MultiTape NativePrograms

theorem bit_intCast {R : Type} [Ring R] (b : Bool) : ((bit b:ℤ):R)=bit b := by
  cases b <;> simp [bit]

def initial {I R : Type} [Ring R] (ports : List I) (x : I→Bool) (i : ℕ) : R:=
  match ports[i/18]? with
  | none=>0
  | some j=>bit (x j)

theorem initial_value {I R : Type} [Ring R] (ports : List I) (x : I→Bool) (i : ℕ) :
    initial (R:=R) ports x (18*i)=bit (RelativeSSA.peek (ports.map x) i) := by
  rw [initial,Nat.mul_div_cancel_left i (by decide : 0<18)]
  unfold RelativeSSA.peek
  rw [List.getElem?_map]
  cases h:ports[i]? <;> rfl

theorem literal_value {I R : Type} [Ring R] (ports : List I) (gs : List RelativeSSA.Gate) (x : I→Bool) (i : ℕ) :
    run (compile gs) (initial (R:=R) ports x) (18*i)=
      bit (RelativeSSA.peek (RelativeSSA.eval gs (ports.map x)) i) :=
  compile_correct gs _ _ (initial_value ports x) i

def raw {I : Type} (i : I) (x : I→Bool) : ℤ:=bit (x i)

theorem initial_private {I : Type} (ports : List I) (w i : ℕ) :
    PrivateProgram (raw (I:=I)) [] w (fun x=>initial ports x i) := by
  unfold initial
  cases h:ports[i/18]? with
  | none=>simpa using (PrivateProgram.constant (raw:=raw (I:=I)) [] w 0)
  | some j=>
    convert PrivateProgram.input w j using 1
    funext x
    exact (bit_intCast (R:=FinitePrecision.Word w) (x j)).symm

theorem run_private {I X : Type} (inputs : I→X→ℤ) (ops : List Op) (w : ℕ)
    (s : X→ℕ→FinitePrecision.Word w)
    (legal : ∀i,PrivateProgram inputs [] w (fun x=>s x i)) :
    ∀i,PrivateProgram inputs [] w (fun x=>run ops (s x) i) := by
  induction ops generalizing s with
  | nil=>exact legal
  | cons op ops ih=>
    apply ih
    intro i
    cases i with
    | succ j=>exact legal j
    | zero=>
      cases op with
      | constant b=>
        convert PrivateProgram.constant [] w (bit b:ℤ) using 1
        funext x
        exact (bit_intCast (R:=FinitePrecision.Word w) b).symm
      | add a b=>exact (legal a).add (legal b)
      | sub a b=>exact (legal a).sub (legal b)
      | mul a b=>exact (legal a).mul (legal b)

theorem literal_private {I : Type} (ports : List I) (gs : List RelativeSSA.Gate) (w i : ℕ) :
    PrivateProgram (raw (I:=I)) [] w (fun x=>run (compile gs) (initial ports x) i) :=
  run_private raw (compile gs) w _ (initial_private ports w) i

theorem boolean_private {I : Type} (ports : List I) (gs : List RelativeSSA.Gate) (w i : ℕ) :
    PrivateProgram (raw (I:=I)) [] w
      (fun x=>bit (RelativeSSA.peek (RelativeSSA.eval gs (ports.map x)) i)) := by
  convert literal_private ports gs w (18*i) using 1
  funext x
  exact (literal_value ports gs x i).symm

#print axioms literal_value
#print axioms literal_private
#print axioms boolean_private

end Paper7.NativeBoolean

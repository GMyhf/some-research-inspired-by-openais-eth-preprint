import P6C1DualRailCompiler

namespace Paper6.C1
universe u v w
variable {J : Type u} {R : Type v} {S : Type w}

section Hom
variable [Semiring R] [Semiring S]

@[simp] theorem bitValue_map (f : R →+* S) (b : Bool) :
    f (bitValue (R:=R) b) = bitValue (R:=S) b := by
  cases b <;> simp [bitValue]

@[simp] theorem ArithRef.eval_map {n : Nat} (r : ArithRef J n) (f : R →+* S)
    (raw : J → Bool → R) (old : Fin n → R) :
    r.eval (fun j b => f (raw j b)) (fun i => f (old i)) = f (r.eval raw old) := by
  cases r <;> simp [ArithRef.eval]

@[simp] theorem ArithGate.eval_map {n : Nat} (g : ArithGate J n) (f : R →+* S)
    (raw : J → Bool → R) (old : Fin n → R) :
    g.eval (fun j b => f (raw j b)) (fun i => f (old i)) = f (g.eval raw old) := by
  cases g <;> simp [ArithGate.eval]

theorem ArithCircuit.eval_map {n : Nat} (C : ArithCircuit J n) (f : R →+* S)
    (raw : J → Bool → R) :
    C.eval (fun j b => f (raw j b)) = fun i => f (C.eval raw i) := by
  induction C with
  | nil =>
      funext i
      exact (Nat.not_lt_zero i.val i.isLt).elim
  | @snoc n prev g IH =>
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [ArithCircuit.eval, Fin.lastCases_last, IH, ArithGate.eval_map]
      · simp only [ArithCircuit.eval, Fin.lastCases_castSucc, IH]

theorem Compiled.read_map {n : Nat} (a : Compiled J n) (f : R →+* S)
    (raw : J → Bool → R) (i : Fin n) :
    a.read (fun j b => f (raw j b)) i = ((f (a.read raw i).1), f (a.read raw i).2) := by
  simp only [Compiled.read, ArithCircuit.eval_map, ArithRef.eval_map]

end Hom

/-- The arithmetic expression used by the executable compiler is exactly
the dual-rail gate identity that the old NonlinearProgram verified. The
implementation additionally works without subtraction (over Nat). -/
theorem agrees_with_published_and [CommRing R] (a b : Bool) :
    NonlinearProgram.andRails (bitValue (R:=R) a) (bitValue (!a))
        (bitValue b) (bitValue (!b)) = bitPair (R:=R) (a && b) :=
  and_bitPair a b

/-- The SAME emitted gate records and addresses are evaluated over the
nonnegative integers and at every fixed precision p. Every physical
register, not just the specified output, is consistently reduced. -/
theorem same_schedule_nat_mod {n : Nat} (C : BoolCircuit J n)
    (raw : J → Bool → Nat) (p : Nat) :
    let cast := Nat.castRingHom (ZMod (2^p))
    (∀ i : Fin (compile C).slots,
      (compile C).code.eval (fun j b => cast (raw j b)) i =
        cast ((compile C).code.eval raw i)) ∧
    (∀ i : Fin n,
      (compile C).read (fun j b => cast (raw j b)) i =
        (cast ((compile C).read raw i).1, cast ((compile C).read raw i).2)) := by
  exact ⟨congrFun ((compile C).code.eval_map (Nat.castRingHom (ZMod (2^p))) raw),
    fun i => (compile C).read_map (Nat.castRingHom (ZMod (2^p))) raw i⟩

/-- For legal input rails at any positive precision the ordinary Boolean
result and its complement are present as distinct bit codes in the
declared ring, in precisely the reused compile output. -/
theorem c1_nat_and_mod {n : Nat} (C : BoolCircuit J n)
    (bits : J → Bool) (raw : J → Bool → Nat)
    (legal : ∀ j, (raw j true, raw j false) = bitPair (R:=Nat) (bits j))
    (p : Nat) (hp : 0<p) :
    (∀ i : Fin n, (compile C).read raw i = bitPair (R:=Nat) (C.eval bits i) ∧
      (compile C).read (fun j b => (raw j b : ZMod (2^p))) i =
        bitPair (R:=ZMod (2^p)) (C.eval bits i)) ∧
      Function.Injective (bitValue (R:=ZMod (2^p))) := by
  refine ⟨?_, ?_⟩
  · intro i
    have h := compile_correct C bits raw legal i
    refine ⟨h,?_⟩
    let f := Nat.castRingHom (ZMod (2^p))
    change (compile C).read (fun j b => f (raw j b)) i = _
    calc
      _ = (f ((compile C).read raw i).1, f ((compile C).read raw i).2) :=
        (same_schedule_nat_mod C raw p).2 i
      _ = (f (bitPair (R:=Nat) (C.eval bits i)).1, f (bitPair (R:=Nat) (C.eval bits i)).2) :=
        congrArg (fun z : Nat × Nat => (f z.1, f z.2)) h
      _ = _ := by simp only [bitPair, bitValue_map]
  · intro a b e
    cases a <;> cases b
    · rfl
    · exact (precision_distinguishes p hp e).elim
    · exact (precision_distinguishes p hp e.symm).elim
    · rfl

#print axioms ArithCircuit.eval_map
#print axioms agrees_with_published_and
#print axioms same_schedule_nat_mod
#print axioms c1_nat_and_mod

end Paper6.C1

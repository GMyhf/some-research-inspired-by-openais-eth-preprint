import Paper7.FinitePrecisionLowControl
import Paper7.FinitePrecisionScalarization
import Paper7.FinitePrecisionWord
import Mathlib.FieldTheory.Finite.GaloisField

/-! Change of scalars for an actual unit-rational straight-line program.
Arbitrary unital homomorphisms preserve every successful execution.
Field homomorphisms additionally reflect the failure of a division. -/

namespace Paper7.RationalTransport

open SharedCircuit RationalCircuit FinitePrecision

variable {I A S T:Type*} [CommRing A] [CommRing S] [CommRing T]

private theorem unit_hom (ψ:S→+*T) (x:S) (hx:IsUnit x) :
    ψ (Ring.inverse x)=Ring.inverse (ψ x) := by
  have eu:=congrArg ψ (Ring.mul_inverse_cancel x hx)
  rw [map_mul,map_one] at eu
  calc
    _=(Ring.inverse (ψ x)*ψ x)*ψ (Ring.inverse x) := by rw [Ring.inverse_mul_cancel _ (hx.map ψ),one_mul]
    _=_ := by rw [mul_assoc,eu,mul_one]

theorem gate (φ:A→+*S) (ψ:S→+*T) (x:I→A) {m:ℕ} (g:Gate I A m) (old:Fin m→S) (y:S)
    (success:UnitCircuit.value φ x g old=some y) :
    UnitCircuit.value (ψ.comp φ) x g (ψ ∘ old)=some (ψ y) := by
  cases g with
  | input i=>simpa only [UnitCircuit.value,Option.some.injEq,RingHom.comp_apply] using congrArg ψ (Option.some.inj success)
  | constant c=>simpa only [UnitCircuit.value,Option.some.injEq,RingHom.comp_apply] using congrArg ψ (Option.some.inj success)
  | add i j=>simpa only [UnitCircuit.value,Option.some.injEq,map_add,Function.comp_apply] using congrArg ψ (Option.some.inj success)
  | sub i j=>simpa only [UnitCircuit.value,Option.some.injEq,map_sub,Function.comp_apply] using congrArg ψ (Option.some.inj success)
  | mul i j=>simpa only [UnitCircuit.value,Option.some.injEq,map_mul,Function.comp_apply] using congrArg ψ (Option.some.inj success)
  | div i j=>
    simp only [UnitCircuit.value] at success ⊢
    split at success
    next h=>
      rw [if_pos (show IsUnit ((ψ ∘ old) j) from h.map ψ)]
      rw [←Option.some.inj success,map_mul,unit_hom ψ _ h]
      rfl
    next=>contradiction

theorem registers (φ:A→+*S) (ψ:S→+*T) (x:I→A) {m:ℕ} (P:Program (Gate I A) m) (old:Fin m→S)
    (success:UnitCircuit.evaluate φ x P=some old) :
    UnitCircuit.evaluate (ψ.comp φ) x P=some (ψ ∘ old) := by
  induction P with
  | empty=>exact congrArg some (funext fun i=>i.elim0)
  | @push k P g ih=>
    cases eq:UnitCircuit.evaluate φ x P with
    | none=>simp [UnitCircuit.evaluate,eq] at success
    | some prev=>
      cases ey:UnitCircuit.value φ x g prev with
      | none=>simp [UnitCircuit.evaluate,eq,ey] at success
      | some y=>
        have eo:Fin.cases y prev=old:=by simpa only [UnitCircuit.evaluate,eq,ey,Option.bind_eq_bind,Option.bind_some,
          Option.pure_def,Option.some.injEq] using success
        rw [←eo]
        simp only [UnitCircuit.evaluate,ih prev eq,gate φ ψ x g prev y ey,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
          Option.some.injEq]
        exact funext fun i=>Fin.cases rfl (fun _=>rfl) i

theorem legal_run (φ:A→+*S) (ψ:S→+*T) (x:I→A) (tr:Trace I A) (y:S)
    (success:UnitCircuit.run φ tr x=some y) :
    UnitCircuit.run (ψ.comp φ) tr x=some (ψ y) := by
  cases eq:UnitCircuit.evaluate φ x tr.program with
  | none=>simp [UnitCircuit.run,eq] at success
  | some v=>
    have ev:v tr.output=y:=by simpa only [UnitCircuit.run,eq,Option.map_some,Option.some.injEq] using success
    rw [UnitCircuit.run,registers φ ψ x tr.program v eq,Option.map_some,←ev]
    rfl

section Fields

variable {K F L:Type*} [Field K] [Field F] [Field L]

def mapGate (f:F→+*L) {m:ℕ} : Gate I F m→Gate I L m
  | .input i=>.input i
  | .constant x=>.constant (f x)
  | .add i j=>.add i j
  | .sub i j=>.sub i j
  | .mul i j=>.mul i j
  | .div i j=>.div i j

def change (f:F→+*L) : {m:ℕ}→Program (Gate I F) m→Program (Gate I L) m
  | _,.empty=>.empty
  | _,.push P g=>.push (change f P) (mapGate f g)

theorem field_gate (f:F→+*L) (x:I→F) {m:ℕ} (g:Gate I F m) (v:Fin m→F) :
    (mapGate f g).value (f ∘ x) (f ∘ v)=(g.value x v).map f := by
  classical
  cases g with
  | input i=>rfl
  | constant c=>rfl
  | add i j=>simp [mapGate,Gate.value]
  | sub i j=>simp [mapGate,Gate.value]
  | mul i j=>simp [mapGate,Gate.value]
  | div i j=>by_cases zero:v j=0 <;> simp [mapGate,Gate.value,zero]

theorem field_registers (f:F→+*L) (x:I→F) {m:ℕ} (P:Program (Gate I F) m) :
    RationalCircuit.evaluate (f ∘ x) (change f P)=(RationalCircuit.evaluate x P).map (fun v=>f ∘ v) := by
  induction P with
  | empty=>exact congrArg some (funext fun i=>i.elim0)
  | @push m P g ih=>
    simp only [change,RationalCircuit.evaluate,ih]
    cases e:RationalCircuit.evaluate x P with
    | none=>rfl
    | some v=>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,field_gate]
      cases y:g.value x v with
      | none=>rfl
      | some z=>
        change some (Fin.cases (f z) (f ∘ v))=some (f ∘ Fin.cases z v)
        exact congrArg some (funext fun i=>Fin.cases rfl (fun _=>rfl) i)

def changeTrace (f:F→+*L) (tr:Trace I F) : Trace I L := ⟨tr.length,change f tr.program,tr.output⟩

theorem field_run (f:F→+*L) (x:I→F) (tr:Trace I F) :
    (changeTrace f tr).run (f ∘ x)=(tr.run x).map f := by
  simp only [Trace.run,changeTrace,field_registers]
  cases e:RationalCircuit.evaluate x tr.program <;> rfl

theorem word_to_field (p:ℕ) (f:Word p→+*F) : ringChar F=2 := by
  have hn : (2:Word p)^p=0 := by exact_mod_cast ZMod.natCast_self (2^p)
  have zero : (2:F)^p=0 := by simpa only [map_pow,map_ofNat,map_zero] using congrArg f hn
  have two : (2:F)=0 := by
    by_contra h
    exact pow_ne_zero p h zero
  exact CharP.ringChar_of_prime_eq_zero Nat.prime_two (by exact_mod_cast two)

variable [Algebra K F]

theorem coordinate_not_extension_linear {J:Type*} (basis:Module.Basis J K F) (i j:J) (distinct:i≠j) :
    ¬∃f:F→ₗ[F]F,∀x,f x=algebraMap K F (basis.repr x i) := by
  classical
  rintro ⟨f,he⟩
  have scalar (x:F) : f x=x*f 1 := by simpa only [smul_eq_mul,mul_one] using f.map_smul x (1:F)
  have hi : f (basis i)=1 := by simp [he]
  have hj : f (basis j)=0 := by simp [he,distinct.symm]
  rw [scalar,mul_eq_zero] at hj
  have hz:=hj.resolve_left (basis.ne_zero j)
  rw [scalar,hz,mul_zero] at hi
  exact zero_ne_one hi

/-- The quadratic binary field gives the advertised literal example. -/
theorem four_coordinate :
    let B:=Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 2) (GaloisField.finrank 2 (by decide : 2≠0))
    ¬∃f:GaloisField 2 2→ₗ[GaloisField 2 2]GaloisField 2 2,∀x,
      f x=algebraMap (ZMod 2) (GaloisField 2 2) (B.repr x 0) := by
  intro B
  exact coordinate_not_extension_linear B 0 1 (by decide)

end Fields

#print axioms legal_run
#print axioms field_run
#print axioms four_coordinate
#print axioms word_to_field
#print axioms coordinate_not_extension_linear

end Paper7.RationalTransport

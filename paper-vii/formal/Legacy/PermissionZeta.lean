import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Permission counts on a finite Boolean cube. A free permission sums over
the two possible hard states. On any split the two cube transforms can be
inverted separately over any additive commutative group, including ZMod (2^p).
No complexity lower bound is used in this file. -/

namespace PermissionZeta

inductive Bits : Nat → Type
  | nil : Bits 0
  | cons {n : Nat} (bit : Bool) (tail : Bits n) : Bits (n+1)
  deriving DecidableEq

def admissible : {n : Nat} → Bits n → List (Bits n)
  | _, .nil => [.nil]
  | _, .cons false a => (admissible a).map (.cons false)
  | _, .cons true a =>
    (admissible a).map (.cons false) ++ (admissible a).map (.cons true)

def zeta {G : Type*} [AddCommMonoid G] :
    (n : Nat) → (Bits n → G) → Bits n → G
  | 0, f, .nil => f .nil
  | n+1, f, .cons false a => zeta n (fun x => f (.cons false x)) a
  | n+1, f, .cons true a =>
    zeta n (fun x => f (.cons false x)) a + zeta n (fun x => f (.cons true x)) a

theorem zeta_eq_sum {G : Type*} [AddCommMonoid G] (n : Nat)
    (f : Bits n → G) (a : Bits n) :
    zeta n f a = ((admissible a).map f).sum := by
  induction a with
  | nil => simp [zeta, admissible]
  | @cons n b a ih =>
    cases b <;> simp [zeta, admissible, List.map_map, Function.comp_def, ← ih]

def mobius {G : Type*} [AddCommGroup G] :
    (n : Nat) → (Bits n → G) → Bits n → G
  | 0, f, .nil => f .nil
  | n+1, f, .cons false a => mobius n (fun x => f (.cons false x)) a
  | n+1, f, .cons true a =>
    mobius n (fun x => f (.cons true x) - f (.cons false x)) a

theorem mobius_zeta {G : Type*} [AddCommGroup G] (n : Nat) (f : Bits n → G) :
    mobius n (zeta n f) = f := by
  induction n with
  | zero => funext a; cases a; rfl
  | succ n ih =>
    funext a
    cases a with
    | cons b a =>
      cases b <;> simp [zeta, mobius, ih]

theorem zeta_mobius {G : Type*} [AddCommGroup G] (n : Nat) (f : Bits n → G) :
    zeta n (mobius n f) = f := by
  induction n with
  | zero => funext a; cases a; rfl
  | succ n ih =>
    funext a
    cases a with
    | cons b a =>
      cases b <;> simp [zeta, mobius, ih]

def soften {G : Type*} [AddCommMonoid G] (r s : Nat)
    (T : Bits r → Bits s → G) (a : Bits r) (b : Bits s) : G :=
  zeta r (fun x => zeta s (T x) b) a

def harden {G : Type*} [AddCommGroup G] (r s : Nat)
    (T : Bits r → Bits s → G) (x : Bits r) (y : Bits s) : G :=
  mobius s (fun b => mobius r (fun a => T a b) x) y

theorem soften_eq_double_sum {G : Type*} [AddCommMonoid G] (r s : Nat)
    (T : Bits r → Bits s → G) (a : Bits r) (b : Bits s) :
    soften r s T a b =
    ((admissible a).map (fun x => ((admissible b).map (T x)).sum)).sum := by
  simp [soften, zeta_eq_sum]

theorem harden_soften {G : Type*} [AddCommGroup G] (r s : Nat)
    (T : Bits r → Bits s → G) : harden r s (soften r s T) = T := by
  funext x y
  simp [harden, soften, mobius_zeta]

theorem soften_harden {G : Type*} [AddCommGroup G] (r s : Nat)
    (T : Bits r → Bits s → G) : soften r s (harden r s T) = T := by
  funext x y
  change zeta r (fun u =>
    zeta s (mobius s (fun v => mobius r (fun i => T i v) u)) y) x = T x y
  simp [zeta_mobius]

#print axioms zeta_eq_sum
#print axioms mobius_zeta
#print axioms zeta_mobius
#print axioms soften_eq_double_sum
#print axioms harden_soften
#print axioms soften_harden

end PermissionZeta

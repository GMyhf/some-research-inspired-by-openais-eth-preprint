import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Deterministic two-party binary communication with arbitrary local transition
functions and arbitrary Bob-local outputs. Public coins are arbitrary finite
distributions over deterministic behaviors of bounded cost. -/

namespace Paper7.FourierProtocol

open scoped BigOperators

def sign (b : Bool) : ℝ := if b then -1 else 1

inductive Tree (X Y : Type*) where
  | leaf (b : Y→Bool)
  | alice (a : X→Bool) (yes no : Tree X Y)
  | bob (b : Y→Bool) (yes no : Tree X Y)

namespace Tree

variable {X Y : Type*}

def depth : Tree X Y → ℕ
  | .leaf _ => 0
  | .alice _ t s | .bob _ t s => max t.depth s.depth + 1

def eval : Tree X Y → X→Y→Bool
  | .leaf b, _, y => b y
  | .alice a t s, x, y => if a x then t.eval x y else s.eval x y
  | .bob b t s, x, y => if b y then t.eval x y else s.eval x y

def restrict (t : Tree X Y) {U V : Type*} (f : U→X) (g : V→Y) : Tree U V :=
  match t with
  | .leaf b => .leaf (b ∘ g)
  | .alice a t s => .alice (a ∘ f) (t.restrict f g) (s.restrict f g)
  | .bob b t s => .bob (b ∘ g) (t.restrict f g) (s.restrict f g)

@[simp] theorem restrict_depth (t : Tree X Y) {U V : Type*} (f : U→X) (g : V→Y) :
    (t.restrict f g).depth=t.depth := by induction t <;> simp [restrict,depth, *]

@[simp] theorem restrict_eval (t : Tree X Y) {U V : Type*} (f : U→X) (g : V→Y) (x : U) (y : V) :
    (t.restrict f g).eval x y=t.eval (f x) (g y) := by induction t <;> simp [restrict,eval, *]

end Tree

def corr {X Y : Type*} (w : X→Y→ℝ) (b : X→Y→Bool) (A : Finset X) (B : Finset Y) : ℝ :=
  ∑x∈A,∑y∈B,sign (b x y)*w x y

private theorem split_sum {X : Type*} (A : Finset X) (p : X→Bool) (f g : X→ℝ) :
    (∑x∈A, if p x then f x else g x)=
    (∑x∈A.filter (fun x => p x), f x)+(∑x∈A.filter (fun x => ¬p x),g x) := by
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases p x <;> simp

private theorem merge {U V : ℝ} (hu : 0≤U) (hv : 0≤V) :
    Real.sqrt U+Real.sqrt V≤Real.sqrt (2*(U+V)) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (Real.sqrt U-Real.sqrt V),Real.sq_sqrt hu, Real.sq_sqrt hv]

theorem corr_bound {X Y : Type*} (w : X→Y→ℝ) (N : ℝ) (hn : 0≤N)
    (hleaf : ∀(b : Y→Bool) (A : Finset X) (B : Finset Y),
      |corr w (fun _ => b) A B|≤Real.sqrt (N*A.card*B.card))
    (t : Tree X Y) (C : ℕ) (hd : t.depth≤C) (A : Finset X) (B : Finset Y) :
    |corr w t.eval A B|≤Real.sqrt (N*2^C*A.card*B.card) := by
  classical
  induction t generalizing C A B with
  | leaf b =>
    apply (hleaf b A B).trans
    apply Real.sqrt_le_sqrt
    have hp : (1:ℝ)≤2^C := one_le_pow₀ (by norm_num)
    gcongr
    simpa using mul_le_mul_of_nonneg_left hp hn
  | alice p t s it is =>
    cases C with
    | zero => simp [Tree.depth] at hd
    | succ C =>
      have hts : t.depth≤C ∧ s.depth≤C := by simpa [Tree.depth] using hd
      let A₁ := A.filter (fun x => p x)
      let A₂ := A.filter (fun x => ¬p x)
      have hc : (A₁.card:ℝ)+A₂.card=A.card := by
        exact_mod_cast A.filter_card_add_filter_neg_card_eq_card (fun x => p x)
      have he : corr w (Tree.alice p t s).eval A B = corr w t.eval A₁ B + corr w s.eval A₂ B := by
        dsimp only [corr,A₁,A₂]
        rw [← split_sum]
        apply Finset.sum_congr rfl
        intro x _; cases h : p x <;> simp [Tree.eval,h]
      rw [he]
      refine (abs_add_le _ _).trans ((add_le_add (it C hts.1 A₁ B) (is C hts.2 A₂ B)).trans ?_)
      refine (merge (by positivity) (by positivity)).trans_eq ?_
      congr 1
      rw [pow_succ,←hc]
      ring
  | bob p t s it is =>
    cases C with
    | zero => simp [Tree.depth] at hd
    | succ C =>
      have hts : t.depth≤C ∧ s.depth≤C := by simpa [Tree.depth] using hd
      let B₁ := B.filter (fun y => p y)
      let B₂ := B.filter (fun y => ¬p y)
      have hc : (B₁.card:ℝ)+B₂.card=B.card := by
        exact_mod_cast B.filter_card_add_filter_neg_card_eq_card (fun y => p y)
      have he : corr w (Tree.bob p t s).eval A B = corr w t.eval A B₁ + corr w s.eval A B₂ := by
        dsimp only [corr,B₁,B₂]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _; rw [← split_sum]; apply Finset.sum_congr rfl
        intro y _; cases h : p y <;> simp [Tree.eval,h]
      rw [he]
      refine (abs_add_le _ _).trans ((add_le_add (it C hts.1 A B₁) (is C hts.2 A B₂)).trans ?_)
      refine (merge (by positivity) (by positivity)).trans_eq ?_
      congr 1
      rw [pow_succ,←hc]
      ring

/- The coin type may index distinct behaviors, aggregating all coins with
the same induced input/output table. -/
theorem public_coin_bound {X Y Ω : Type*} [Fintype Ω] (ρ : Ω→ℝ) (hρ : ∀o,0≤ρ o)
    (htot : ∑o,ρ o=1) (p : Ω→Tree X Y) (C : ℕ) (hC : ∀o,(p o).depth≤C)
    (target : X→Y→Bool) (ε : ℝ) (w : X→Y→ℝ) (A : Finset X) (B : Finset Y) (N : ℝ) (hN : 0≤N)
    (hrect : ∀(b : Y→Bool) (U : Finset X) (V : Finset Y),
      |corr w (fun _ => b) U V|≤Real.sqrt (N*U.card*V.card))
    (hsign : ∀x∈A,∀y∈B,sign (target x y)*w x y=|w x y|)
    (herr : ∀x∈A,∀y∈B, ∑o, (if (p o).eval x y≠target x y then ρ o else 0)≤ε) :
    (1-2*ε)*(∑x∈A,∑y∈B,|w x y|)≤Real.sqrt (N*2^C*A.card*B.card) := by
  classical
  have hentry (x : X) (hx : x∈A) (y : Y) (hy : y∈B) :
      (1-2*ε)*|w x y|≤∑o,ρ o*(sign ((p o).eval x y)*w x y) := by
    have he (o : Ω) : ρ o*(sign ((p o).eval x y)*w x y)=
        (ρ o-2*(if (p o).eval x y≠target x y then ρ o else 0))*|w x y| := by
      rw [←hsign x hx y hy]
      cases (p o).eval x y <;> cases target x y <;> simp [sign] <;> ring
    simp_rw [he]
    rw [←Finset.sum_mul,Finset.sum_sub_distrib,←Finset.mul_sum,htot]
    exact mul_le_mul_of_nonneg_right (by linarith [herr x hx y hy]) (abs_nonneg _)
  calc
    _ = ∑x∈A,∑y∈B,(1-2*ε)*|w x y| := by simp_rw [Finset.mul_sum]
    _ ≤ ∑x∈A,∑y∈B,∑o,ρ o*(sign ((p o).eval x y)*w x y) :=
      Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (hentry x hx))
    _ = ∑o,ρ o*corr w (p o).eval A B := by
      simp only [corr,Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _; rw [Finset.sum_comm]
    _ ≤ ∑o,ρ o*Real.sqrt (N*2^C*A.card*B.card) := Finset.sum_le_sum (fun o _ =>
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (corr_bound w N hN hrect (p o) C (hC o) A B)) (hρ o))
    _ = _ := by rw [←Finset.sum_mul,htot,one_mul]

#print axioms corr_bound
#print axioms public_coin_bound

end Paper7.FourierProtocol

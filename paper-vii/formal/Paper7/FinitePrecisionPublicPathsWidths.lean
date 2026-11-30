import Paper7.FinitePrecisionPublicPaths

/-! Turn the live longest-path demands into the bounded gate widths of
the integer evaluator. Dead records keep their indices as zero-width
constants, so a dead shift requests no digits from its former input. -/

namespace Paper7.NumericalPrecision.PublicPaths
open SharedCircuit BinaryTrace
variable {I : Type} {n : ℕ}

def Closed : {n : ℕ} → Program (Op I) n → (Fin n → Option ℕ) → Prop
  | _,.empty,_ => True
  | _,.push p g,need => Closed p (need ∘ Fin.succ) ∧
      ∀b,need 0=some b → ∀j s,edge g j=some s → Allows (need j.succ) (s+b)

theorem sweep_closed (p : Program (Op I) n) (desired : Fin n → Option ℕ) :
    Closed p (sweep p desired) := by
  induction p with
  | empty => trivial
  | push p g ih =>
    refine ⟨ih (transfer g desired),?_⟩
    intro b live j s step
    apply sweep_base p (transfer g desired) j (s+b)
    apply (allows_joined ..).mpr
    exact Or.inr ((allows_plus ..).mpr ⟨s,b,step,⟨b,live,le_rfl⟩,le_rfl⟩)

def width (target : ℕ) : Option ℕ → ℕ
  | none => 0
  | some r => target+r

def peak (target : ℕ) (need : Fin n → Option ℕ) :=
  Finset.univ.sup (fun i => width target (need i))

theorem width_le_peak (target : ℕ) (need : Fin n → Option ℕ) (i : Fin n) :
    width target (need i)≤peak target need := by
  unfold peak
  exact Finset.le_sup (f:=fun j => width target (need j)) (Finset.mem_univ i)

def retain (g : Op I n) : Option ℕ → Op I n
  | some _ => g
  | none => .constant 0

def label (target P : ℕ) : {n : ℕ} → Program (Op I) n → (need : Fin n → Option ℕ) →
    (∀i,width target (need i)≤P) → Program (BinaryTrace.Gate I P) n
  | _,.empty,_,_ => .empty
  | _,.push p g,need,cap =>
    .push (label target P p (need ∘ Fin.succ) (fun i => cap i.succ))
      ⟨width target (need 0),cap 0,retain g (need 0)⟩

theorem label_widths (target P : ℕ) (p : Program (Op I) n) (need : Fin n → Option ℕ)
    (cap : ∀i,width target (need i)≤P) (i : Fin n) :
    widths (label target P p need cap) i=width target (need i) := by
  induction p with
  | empty => exact i.elim0
  | push p g ih => exact Fin.cases rfl (fun j => ih (need ∘ Fin.succ) (fun a => cap a.succ) j) i

theorem label_adequate (target P : ℕ) (p : Program (Op I) n) (need : Fin n → Option ℕ)
    (cap : ∀i,width target (need i)≤P) (closed : Closed p need) :
    Adequate (label target P p need cap) := by
  induction p with
  | empty => trivial
  | push p g ih =>
    refine ⟨ih (need ∘ Fin.succ) (fun i => cap i.succ) closed.1,?_⟩
    dsimp only [BinaryTrace.Gate.Adequate]
    cases h : need 0 with
    | none => simp [retain]
    | some b =>
      have parent (j) (s : ℕ) (step : edge g j=some s) :
          width target (some b)+s≤width target (need j.succ) := by
        obtain ⟨q,eq,le⟩ := closed.2 b h j s step
        rw [eq]
        simp only [width]
        omega
      cases g with
      | input i | constant z => simp [retain]
      | ring op i j =>
        simp only [retain,label_widths,Function.comp_apply]
        exact ⟨(parent i 0 (by simp [edge])).trans' (Nat.le_refl _),
          (parent j 0 (by simp [edge])).trans' (Nat.le_refl _)⟩
      | shift i s =>
        simp only [retain,label_widths,Function.comp_apply]
        exact parent i s (by simp [edge])

theorem path_same (p : Program (Op I) n) (i : Fin n) (s : ℕ) : Path p i i s ↔ s=0 := by
  induction p with
  | empty => exact i.elim0
  | push p g ih => exact Fin.cases Iff.rfl (fun j => ih j) i

theorem longest_self (p : Program (Op I) n) (out : Fin n) : longest p out out=some 0 :=
  (longest_some ..).mpr ⟨path_refl ..,fun s h => Nat.le_zero.mpr ((path_same p out s).mp h)⟩

def labeled (p : Program (Op I) n) (out : Fin n) (target : ℕ) :
    Program (BinaryTrace.Gate I (peak target (longest p out))) n :=
  label target _ p (longest p out) (width_le_peak target _)

theorem labeled_adequate (p : Program (Op I) n) (out : Fin n) (target : ℕ) :
    Adequate (labeled p out target) :=
  label_adequate target _ p _ _ (sweep_closed p (seed out))

theorem labeled_width (p : Program (Op I) n) (out : Fin n) (target : ℕ) (j : Fin n) :
    widths (labeled p out target) j=width target (longest p out j) :=
  label_widths target _ p _ _ j

end Paper7.NumericalPrecision.PublicPaths

#print axioms Paper7.NumericalPrecision.PublicPaths.labeled_adequate
#print axioms Paper7.NumericalPrecision.PublicPaths.labeled_width

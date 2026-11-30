import Paper7.AlgebraBalancedWires
import Paper7.AlgebraBinarySharing

/-! The same physical half-edge placement also admits a different tensor
with one shared alphabet. Its graph polynomial, cut factorizations and
price all use this single label. -/

noncomputable section

namespace Paper7.BalancedFactors.SharedLabel

open Finset MvPolynomial EuclideanCuts
open scoped BigOperators Classical Matrix

variable {V E K : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Field K]

def polynomial (p : E → Bool → V) (q : ℕ) : Poly (SlotVar p (fun _ => q)) K :=
  ∑ a : Fin q, ∏ v : V, X (chosen p (fun _ => q) (fun _ _ => a) v)

def table (E K : Type) [Field K] (q : ℕ) : Tensor (fun _ : E => q) K :=
  fun x => ∑ a : Fin q, if ∀ e b, x e b = a then 1 else 0

omit [DecidableEq E] in
theorem slot_coefficients (p : E → Bool → V) (q : ℕ) :
    coefficients (Fintype.card V) (polynomial (K := K) p q) ∘ slotIndex p (fun _ => q) = table E K q := by
  funext x
  change coeff (selection (chosen p _ x) univ) (∑ a : Fin q, ∏ v, X (chosen p _ (fun _ _ => a) v)) = _
  simp_rw [← mono_selection (K := K) _ univ,coeff_sum,coeff_monomial]
  apply sum_congr rfl
  intro a _
  have h : selection (chosen p _ (fun _ _ => a)) univ = selection (chosen p _ x) univ ↔ ∀ e b, x e b = a := by
    rw [(selections_injective p (fun _ => q)).eq_iff]
    constructor
    · intro eq e b; exact (congrFun (congrFun eq e) b).symm
    · intro eq; exact funext fun e => funext fun b => (eq e b).symm
  by_cases common : ∀ e b, x e b = a
  · rw [if_pos (h.mpr common),if_pos common]
  · rw [if_neg (fun sel => common (h.mp sel)),if_neg common]

private theorem product {G : Type} (n : ℕ) (f : Fin n → Poly G K) (affine : ∀ i, (f i).totalDegree ≤ 1) :
    BinarySharing.Extends (Empty.elim : Empty → Poly G K) (fun _ : Unit => ∏ i, f i) n := by
  induction n with
  | zero => simpa using (BinarySharing.free (x := (Empty.elim : Empty → Poly G K))
      (y := fun _ : Unit => (1 : Poly G K)) (fun _ => Or.inr (by simp)))
  | succ n ih =>
    have head := BinarySharing.free (x := (Empty.elim : Empty → Poly G K)) (y := fun _ : Unit => f 0)
      (fun _ => Or.inr (affine 0))
    have tail := ih (fun i => f i.succ) (fun i => affine i.succ)
    simpa only [Binary.value,Fin.prod_univ_succ,Nat.zero_add] using BinarySharing.combine .mul head tail

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A genuine shared binary circuit over the vertex-slot variables. -/
theorem small_circuit (p : E → Bool → V) (q : ℕ) :
    BinarySharing.Known (fun _ : Unit => polynomial (K := K) p q) (q * Fintype.card V + q) := by
  let x : Empty → Poly (SlotVar p (fun _ => q)) K := Empty.elim
  let term (a : Fin q) (v : V) : Poly (SlotVar p (fun _ => q)) K := X (chosen p _ (fun _ _ => a) v)
  have block (a : Fin q) : BinarySharing.Extends x (fun _ : Unit => ∏ v, term a v) (Fintype.card V) := by
    have h := product (Fintype.card V) (fun i => term a ((Fintype.equivFin V).symm i)) (by intro i; simp [term])
    rwa [(Fintype.equivFin V).symm.prod_comp (term a)] at h
  have total := BinarySharing.sum x q (fun a => ∏ v, term a v) (fun _ => Fintype.card V) block
  have initial : BinarySharing.Known (Sum.elim x x) 0 := by
    refine ⟨0,le_rfl,.empty,fun z => z.elim Empty.elim Empty.elim,fun z => z.elim Empty.elim Empty.elim⟩
  have evaluated := total Empty 0 x initial
  obtain ⟨c,hc,prog,ref,correct⟩ := evaluated
  exact ⟨c,by simpa [Nat.mul_comm] using hc,prog,(fun _ => ref (.inr ())),fun _ => correct (.inr ())⟩

theorem cut_rank (o : E → Bool → Bool) (q : ℕ) : (cutMatrix (fun _ => q) o (table E K q)).rank ≤ q := by
  let all (s : Bool) (z : Local (fun _ => q) o s) (a : Fin q) := ∀ e b h, z e b h = a
  let L : Matrix (Local (fun _ => q) o true) (Fin q) K := fun z a => if all true z a then 1 else 0
  let R : Matrix (Fin q) (Local (fun _ => q) o false) K := fun a z => if all false z a then 1 else 0
  have factors : cutMatrix (fun _ => q) o (table E K q) = L * R := by
    ext l r
    rw [Matrix.mul_apply]
    unfold cutMatrix table
    apply sum_congr rfl
    intro a _
    have equivalent : (∀ e b, splitLabels (fun _ => q) o l r e b = a) ↔ all true l a ∧ all false r a := by
      constructor
      · intro h
        constructor <;> intro e b he <;> simpa [splitLabels,he] using h e b
      · rintro ⟨hl,hr⟩ e b
        cases he : o e b with
        | false => simpa [splitLabels, he] using hr e b he
        | true => simpa [splitLabels, he] using hl e b he
    dsimp only [L, R]
    by_cases same : ∀ e b, splitLabels (fun _ => q) o l r e b = a
    · obtain ⟨hl,hr⟩ := equivalent.mp same
      rw [if_pos same, if_pos hl, if_pos hr, one_mul]
    · rw [if_neg same]
      by_cases hl : all true l a
      · rw [if_neg (fun hr => same (equivalent.mpr ⟨hl,hr⟩)),mul_zero]
      · rw [if_neg hl,zero_mul]
  rw [factors]
  simpa using (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width

#print axioms slot_coefficients
#print axioms small_circuit
#print axioms cut_rank

end Paper7.BalancedFactors.SharedLabel

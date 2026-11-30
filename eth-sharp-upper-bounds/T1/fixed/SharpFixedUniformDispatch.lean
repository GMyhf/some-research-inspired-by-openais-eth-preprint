import SharpFixedCanonicalDispatch
import CanonicalLength
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace SharpETH.Fixed.CanonicalDispatch
noncomputable section
open Paper7 NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SharpUpper.Canonical

def widthOK (k : Nat) (i : Input) : Prop := ∀ row ∈ i.rows, row.length ≤ k

def size (i : Input) : Nat := i.n+i.rows.length+1

def exponent (k K : Nat) (i : Input) (density : ℝ) : ℝ :=
  ((K : ℝ)*(8*(4*(k : ℝ)*density+1)+3)*
    Real.sqrt (1+Real.logb 2 (8*max 1 (k : ℝ))))*
  ((i.n : ℝ)/Real.sqrt (Real.logb 2 ((i.n : ℝ)+16)))

theorem src_length_sq (k : Nat) (i : Input) (hw : widthOK k i) :
    (src i).length+1 ≤ (8+12*k)*(size i)^2 := by
  have digits : ∀ r ∈ i.rows, ∀ c ∈ r, c<2*i.n := by
    intro r hr c hc
    have := CodeNormalization.relation_legal i.n i.rows i.F i.exactRows r hr c hc
    omega
  have raw := (source_length_bounds i.n k i.rows hw digits).2
  let N := size i
  have hn : i.n ≤ N := by dsimp [N,size]; omega
  have hm : i.rows.length ≤ N := by dsimp [N,size]; omega
  have h1 : 1 ≤ N := by dsimp [N,size]; omega
  have hn2 : N ≤ N^2 := by simpa [pow_two] using Nat.mul_le_mul_left N h1
  have nl : i.n+3+4*i.rows.length ≤ 8*N := by dsimp [N,size]; omega
  have nlin := nl.trans (Nat.mul_le_mul_left 8 hn2)
  have multi : k*i.rows.length*(8*i.n+4) ≤ (12*k)*N^2 := by
    calc
      _ ≤ k*N*(12*N) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) (by omega)
      _ = _ := by ring
  change (src i).length+1 ≤ (8+12*k)*N^2
  change (src i).length ≤ _ at raw
  rw [Nat.add_mul]
  omega

/-- Input widths and density are semantic preconditions, not additional bytes.
The solver, power prefactor and exponential coefficient precede all densities. -/
def PositiveSolver (k : Nat) (D : Decider) (d : Fin D.k) (B e K : Nat) : Prop :=
  ∀ i : Input, 0 < i.n → widthOK k i → ∀ density : ℝ, 0 ≤ density →
    (i.F.card : ℝ) ≤ density*i.n →
    let P := B*(size i)^e
    ∃ t : Nat, (t : ℝ) ≤ (P : ℝ)*(2 : ℝ)^(exponent k K i density) ∧
      FileCall.Returns D d (Fields.word (src i)) (Fields.word (out i)) t P

/-- Adds the zero-variable branch without selecting a different machine or
polynomial exponent for different densities. The running time and the space
radius are witnessed by the same actual execution. -/
theorem uniform_count_dispatch (k : Nat) (D : Decider) (d : Fin D.k) (B e K : Nat)
    (positive : PositiveSolver k D d B e K) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ L f : Nat,
      ∀ i : Input, widthOK k i → ∀ density : ℝ, 0 ≤ density →
        (0 < i.n → (i.F.card : ℝ) ≤ density*i.n) →
        let P := L*(size i)^f
        ∃ t : Nat, (t : ℝ) ≤ (P : ℝ)*(2 : ℝ)^(exponent k K i density) ∧
          FileCall.Returns Z z (Fields.word (src i)) (Fields.word (out i)) t P := by
  obtain ⟨Z,z,A,a,Q,b,U,c,route⟩ := selected_count D d
  let J := 8+12*k
  let f := max e (2*max a (max b c))
  let H := A*J^a+1+Q*J^b+U*J^c
  refine ⟨Z,z,H+B,f,?_⟩
  intro i hw density hd hs
  dsimp only
  let N := size i
  let V := (2 : ℝ)^(exponent k K i density)
  have h1 : 1 ≤ N := by dsimp [N,size]; omega
  have sizes : (src i).length+1 ≤ J*N^2 := src_length_sq k i hw
  have pow_mono (p : Nat) (hp : p ≤ f) : N^p ≤ N^f := by
    exact Nat.pow_le_pow_right h1 hp
  have pay (X p : Nat) (hp : 2*p ≤ f) :
      X*((src i).length+1)^p ≤ (X*J^p)*N^f := by
    calc
      _ ≤ X*(J*N^2)^p := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sizes _)
      _ = (X*J^p)*N^(2*p) := by rw [Nat.mul_pow,Nat.pow_mul,Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (pow_mono _ hp)
  have ha : 2*a ≤ f := le_trans (Nat.mul_le_mul_left _ (le_max_left _ _)) (le_max_right _ _)
  have hb : 2*b ≤ f := le_trans (Nat.mul_le_mul_left _ (le_trans (le_max_left _ _) (le_max_right _ _))) (le_max_right _ _)
  have hc : 2*c ≤ f := le_trans (Nat.mul_le_mul_left _ (le_trans (le_max_right _ _) (le_max_right _ _))) (le_max_right _ _)
  have hA := pay A a ha
  have hQ := pay Q b hb
  have hU := pay U c hc
  have one : 1 ≤ N^f := Nat.one_le_pow _ _ h1
  have hH : A*((src i).length+1)^a+1+Q*((src i).length+1)^b+U*((src i).length+1)^c ≤ H*N^f := by
    dsimp [H]
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  have hB : B*(size i)^e ≤ B*N^f := Nat.mul_le_mul_left _ (pow_mono _ (le_max_left _ _))
  have hV : 1 ≤ V := by
    apply Real.one_le_rpow (by norm_num)
    dsimp [exponent]
    positivity
  have coverage : H*N^f+B*N^f = (H+B)*N^f := (Nat.add_mul _ _ _).symm
  by_cases zero : i.n=0
  · obtain ⟨u,tu,ok⟩ := route i 0 0 (fun h => by omega)
    simp only [if_pos zero] at tu ok
    have space : max (A*((src i).length+1)^a)
        (Q*((src i).length+1)^b+U*((src i).length+1)^c) ≤ (H+B)*N^f := by omega
    refine ⟨u,?_,space_mono ok space⟩
    have hu' : u ≤ (H+B)*N^f := by omega
    have zexp : exponent k K i density = 0 := by simp [exponent, zero]
    simpa [zexp] using (Nat.cast_le.mpr hu' : (u : ℝ) ≤ ((H+B)*N^f : Nat))
  · obtain ⟨t,time,run⟩ := positive i (Nat.pos_of_ne_zero zero) hw density hd (hs (Nat.pos_of_ne_zero zero))
    obtain ⟨u,tu,ok⟩ := route i t (B*(size i)^e) (fun _ => run)
    simp only [if_neg zero] at tu ok
    have space : max (A*((src i).length+1)^a)
        (Q*((src i).length+1)^b+B*(size i)^e) ≤ (H+B)*N^f := by omega
    refine ⟨u,?_,space_mono ok space⟩
    have hu : u ≤ H*N^f+t := by omega
    have ht : (t : ℝ) ≤ (B*N^f : Nat)*(V : ℝ) := by
      apply time.trans
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) (le_trans zero_le_one hV)
    calc
      (u : ℝ) ≤ (H*N^f : Nat)+(t : ℝ) := by exact_mod_cast hu
      _ ≤ (H*N^f : Nat)*V+(B*N^f : Nat)*V :=
        add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) hV) ht
      _ = _ := by rw [← add_mul,← Nat.cast_add,coverage]

#print axioms src_length_sq
#print axioms uniform_count_dispatch
end
end SharpETH.Fixed.CanonicalDispatch


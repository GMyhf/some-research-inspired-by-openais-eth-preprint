import Paper7.NormalBarrierPoissonProduct

/-! Mark each independent Poisson bucket by uniform suffixes. Finite
truncations retain exact singleton probabilities and give the original
independent-bucket failure bound. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessPoisson

open Finset
open scoped BigOperators NNReal Classical

variable {S : Type} [Fintype S] [DecidableEq S]

def suffixRate (S : Type) [Fintype S] : ℝ≥0 := (Fintype.card S:ℝ≥0)⁻¹

omit [DecidableEq S] in
theorem suffix_rate [Nonempty S] :
    (Fintype.card S:ℝ≥0)*suffixRate S=1 := by
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

def singletonCounts (n : ℕ) (positive : 1≤n) (y : S) : S→Fin (n+1) :=
  fun z=>if z=y then ⟨1,by omega⟩ else 0

omit [Fintype S] in
theorem singleton_value (n : ℕ) (positive : 1≤n) (y z : S) :
    (singletonCounts n positive y z).val=if z=y then 1 else 0 := by
  by_cases h : z=y <;> simp [singletonCounts,h]

omit [Fintype S] in
theorem singleton_injective (n : ℕ) (positive : 1≤n) :
    Function.Injective (singletonCounts (S:=S) n positive) := by
  intro y z h
  by_contra ne
  have e:=congrArg Fin.val (congrFun h y)
  simp [singletonCounts,ne] at e

def markedGood (n : ℕ) (positive : 1≤n) (G : Finset S) (m : S→Fin (n+1)) : Prop :=
  ∃y∈G,m=singletonCounts n positive y

theorem singleton_weight [Nonempty S] (n : ℕ) (positive : 1≤n) (y : S) :
    joint (suffixRate S) (fun z=>(singletonCounts n positive y z).val)=
      Real.exp (-1)/(Fintype.card S:ℝ) := by
  rw [joint_formula]
  have sum : (∑z : S,(singletonCounts n positive y z).val)=1 := by simp only [singleton_value,sum_ite_eq',mem_univ,if_true]
  have fact : (∏z : S,((singletonCounts n positive y z).val.factorial:ℝ))=1 := by
    apply prod_eq_one
    intro z _
    rw [singleton_value]
    split_ifs <;> norm_num
  rw [sum,fact,pow_one,div_one]
  have cancel : (Fintype.card S:ℝ)*(suffixRate S:ℝ)=1 := by exact_mod_cast (suffix_rate (S:=S))
  rw [neg_mul,cancel]
  simp only [suffixRate,NNReal.coe_inv,NNReal.coe_natCast,div_eq_mul_inv]

theorem marked_mass [Nonempty S] (n : ℕ) (positive : 1≤n) (G : Finset S) :
    Records.mass (fun m : S→Fin (n+1)=>joint (suffixRate S) (fun z=>(m z).val)) (markedGood n positive G)=
      (G.card:ℝ)*(Real.exp (-1)/(Fintype.card S:ℝ)) := by
  unfold Records.mass
  have filtered : (univ.filter (markedGood n positive G))=G.image (singletonCounts n positive) := by
    ext m
    simp [markedGood,eq_comm]
  have rewrite : (∑m : S→Fin (n+1),joint (suffixRate S) (fun z=>(m z).val)*Records.ind (markedGood n positive G m))=
      ∑m∈univ.filter (markedGood n positive G),joint (suffixRate S) (fun z=>(m z).val) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro m _
    by_cases h : markedGood n positive G m <;> simp [Records.ind,h]
  rw [rewrite,filtered,sum_image (fun _ _ _ _ h=>singleton_injective n positive h)]
  simp only [singleton_weight,sum_const,nsmul_eq_mul]

theorem truncated_mass (r : ℝ≥0) (n : ℕ) : (∑k : Fin (n+1),mass r k.val)≤1 := by
  have h:=sum_le_hasSum (range (n+1)) (fun k _=>nonnegative r k) (normalized r)
  simpa only [Fin.sum_univ_eq_sum_range] using h

theorem truncated_joint (r : ℝ≥0) (n : ℕ) :
    (∑m : S→Fin (n+1),joint r (fun z=>(m z).val))≤1 := by
  change (∑m : S→Fin (n+1),∏z : S,mass r (m z).val)≤1
  rw [←Fintype.prod_sum (fun (_ : S) (k : Fin (n+1))=>mass r k.val)]
  exact prod_le_one (fun _ _=>sum_nonneg (fun k _=>nonnegative r k.val))
    (fun _ _=>truncated_mass r n)

theorem marked_failure [Nonempty S] (n : ℕ) (positive : 1≤n) (G : Finset S) :
    Records.mass (fun m : S→Fin (n+1)=>joint (suffixRate S) (fun z=>(m z).val))
      (fun m=>¬markedGood n positive G m)≤
      1-(G.card:ℝ)*(Real.exp (-1)/(Fintype.card S:ℝ)) := by
  have split :
      Records.mass (fun m : S→Fin (n+1)=>joint (suffixRate S) (fun z=>(m z).val)) (fun m=>¬markedGood n positive G m)+
      Records.mass (fun m : S→Fin (n+1)=>joint (suffixRate S) (fun z=>(m z).val)) (markedGood n positive G)=
      ∑m : S→Fin (n+1),joint (suffixRate S) (fun z=>(m z).val) := by
    unfold Records.mass
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro m _
    by_cases h : markedGood n positive G m <;> simp [Records.ind,h]
  rw [marked_mass] at split
  have cap:=truncated_joint (S:=S) (suffixRate S) n
  linarith

theorem marked_failure_half [Nonempty S] (n : ℕ) (positive : 1≤n) (G : Finset S)
    (half : Fintype.card S≤2*G.card) :
    Records.mass (fun m : S→Fin (n+1)=>joint (suffixRate S) (fun z=>(m z).val))
      (fun m=>¬markedGood n positive G m)≤1-Real.exp (-1)/2 := by
  apply (marked_failure n positive G).trans
  have cards : (0:ℝ)<Fintype.card S := by exact_mod_cast Fintype.card_pos
  have fraction : (1/2:ℝ)≤(G.card:ℝ)/(Fintype.card S:ℝ) := by
    apply (le_div_iff₀ cards).mpr
    have h : (Fintype.card S:ℝ)≤2*G.card := by exact_mod_cast half
    linarith
  have product:=mul_le_mul_of_nonneg_right fraction (Real.exp_nonneg (-1))
  have rearrange : (G.card:ℝ)/(Fintype.card S:ℝ)*Real.exp (-1)=
      (G.card:ℝ)*(Real.exp (-1)/(Fintype.card S:ℝ)) := by ring
  rw [rearrange] at product
  nlinarith

#print axioms singleton_weight
#print axioms marked_mass
#print axioms marked_failure_half

end Paper7.NormalBarrier.WitnessPoisson
end

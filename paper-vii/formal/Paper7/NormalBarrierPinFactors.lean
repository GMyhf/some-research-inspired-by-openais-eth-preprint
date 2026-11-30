import Paper7.NormalBarrierPinLabels

/-! Signed integer factors for the all-partial-pin threshold example.
An edge internal to either side and an edge crossing it receive the
same two endpoint-wise factors. The extra single term is the leading
weight. -/

noncomputable section
namespace Paper7.NormalBarrier.Peak
open scoped BigOperators
open Crossing DNNF
variable {V:Type} [LinearOrder V] [Fintype V]

def mass (B:ℕ) (S:Finset V) (x:S→Bool) : ℤ := ∏v:S,if x v then (B:ℤ) else 1

theorem weight_split (B:ℕ) (S U:Finset V) :
    mass B S (fun a => decide (a.val∈U))*mass B Sᶜ (fun a => decide (a.val∈U))=(B:ℤ)^U.card := by
  let f (v:V) : ℤ := if v∈U then B else 1
  simp only [mass,decide_eq_true_eq]
  change (∏a:S,f a.val)*(∏a:↥(Sᶜ:Finset V),f a.val)=_
  rw [Finset.prod_coe_sort S f,Finset.prod_coe_sort Sᶜ f,Finset.prod_mul_prod_compl]
  simp [f]

def markSide (S:Finset V) (x:S→Bool) (p:V×V) : ℤ := edgeSide S (fun a => !(x a)) p

def peakLeft (G:Graph V) (S:Finset V) (x:S→Bool) : Option ↥(graphEdges G)→ℤ
  | none => mass (base G) S x
  | some p => -2*mass (base G) S x*markSide S x p.val

def peakRight (G:Graph V) (S:Finset V) (x:S→Bool) : Option ↥(graphEdges G)→ℤ
  | none => mass (base G) S x
  | some p => mass (base G) S x*markSide S x p.val

theorem signed_terms (G:Graph V) (S U:Finset V) :
    ∑j,peakLeft G S (fun a => decide (a.val∈U)) j*peakRight G Sᶜ (fun a => decide (a.val∈U)) j=integerValue G U := by
  let l (p:V×V) := markSide S (fun a => decide (a.val∈U)) p
  let r (p:V×V) := markSide Sᶜ (fun a => decide (a.val∈U)) p
  let A := mass (base G) S (fun a => decide (a.val∈U))
  let B := mass (base G) Sᶜ (fun a => decide (a.val∈U))
  have total : (∑p:↥(graphEdges G),l p.val*r p.val)=((bad G U).card:ℤ) := by
    rw [Finset.sum_coe_sort (graphEdges G) (fun p => l p*r p)]
    have eq := (factored_hits G S (fun i => decide (i∉U))).trans (bad_count G U)
    exact_mod_cast (by simpa [l,r,markSide] using congrArg (fun n:ℕ => (n:ℤ)) eq :
      _=((bad G U).card:ℤ))
  rw [Fintype.sum_option]
  change A*B+(∑p:↥(graphEdges G),(-2*A*l p.val)*(B*r p.val))=_
  have single (p:↥(graphEdges G)) : (-2*A*l p.val)*(B*r p.val)=(-2*(A*B))*(l p.val*r p.val) := by ring
  simp only [single,←Finset.mul_sum,total]
  have eq : A*B=(base G:ℤ)^U.card := weight_split _ S U
  rw [eq,integerValue]; ring

theorem integer_bound [Nonempty V] (G:Graph V) (U:Finset V) :
    |integerValue G U|≤(base G:ℤ)^(Fintype.card V)*(2*((graphEdges G).card:ℤ)+1) := by
  have score : |(1:ℤ)-2*((bad G U).card:ℤ)|≤2*((graphEdges G).card:ℤ)+1 := by
    have b := score_bound G U
    unfold signScore at b
    exact_mod_cast b
  have B : 1≤(base G:ℤ) := by
    have w := Fintype.card_pos (α := V)
    have bb : 1≤base G := by dsimp [base]; nlinarith
    exact_mod_cast bb
  rw [integerValue,abs_mul,abs_of_nonneg (by positivity : 0≤(base G:ℤ)^U.card)]
  exact mul_le_mul (pow_le_pow_right₀ B (Finset.card_le_univ _)) score (abs_nonneg _) (by positivity)

theorem threshold_counterexample [Nonempty V] (G:Graph V) :
    (∀P:V→Option Bool,0<(∑U∈legalInputs P,integerValue G U) ↔ ∃U,allowed P U ∧ accepts G U) ∧
    (∀S U:Finset V,∑j,peakLeft G S (fun a => decide (a.val∈U)) j*peakRight G Sᶜ (fun a => decide (a.val∈U)) j=integerValue G U) ∧
    Fintype.card (Option ↥(graphEdges G))=(graphEdges G).card+1 ∧
    (∀U,|integerValue G U|≤(base G:ℤ)^(Fintype.card V)*(2*((graphEdges G).card:ℤ)+1)) :=
  ⟨partial_threshold G,signed_terms G,by simp,integer_bound G⟩

end Paper7.NormalBarrier.Peak

#print axioms Paper7.NormalBarrier.Peak.threshold_counterexample

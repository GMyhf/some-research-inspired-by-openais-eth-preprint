import Paper7.NormalBarrierGraphCorrelation

/-! Every complex term can use a different original-coordinate cut.
The phase bias and sum of individual correlations are bounded on one
common uniform input law with all cancellations allowed. -/

noncomputable section
namespace Paper7.NormalBarrier.Fourier
open scoped BigOperators
open Crossing QuadraticVerifier DNNF
variable {V J:Type} [Fintype V] [LinearOrder V] [Fintype J]

structure Term (V:Type) [Fintype V] [LinearOrder V] where
  side : Finset V
  left : Cube side→ℂ
  right : Cube ↥(sideᶜ:Finset V)→ℂ

def Term.first (t:Term V) (z:Cube V) := t.left ((split t.side z).1)
def Term.last (t:Term V) (z:Cube V) := t.right ((split t.side z).2)
def value (t:J→Term V) (z:Cube V) := ∑j,(t j).first z*(t j).last z
def energyA (t:J→Term V) := ∑j,second (t j).first
def energyB (t:J→Term V) := ∑j,second (t j).last
def error (G:Graph V) (t:J→Term V) := meanR (fun z => ‖value t z-target G z‖)

theorem meanC_sum {A D:Type*} [Fintype A] [Fintype D] (f:D→A→ℂ) :
    meanC (fun a => ∑j,f j a)=∑j,meanC (f j) := by simp only [meanC,Finset.sum_comm (γ := A),Finset.sum_div]
theorem meanR_sum {A D:Type*} [Fintype A] [Fintype D] (f:D→A→ℝ) :
    meanR (fun a => ∑j,f j a)=∑j,meanR (f j) := by simp only [meanR,Finset.sum_comm (γ := A),Finset.sum_div]
theorem meanC_norm {A:Type*} [Fintype A] (f:A→ℂ) : ‖meanC f‖≤meanR (fun a => ‖f a‖) := by
  simp only [meanC,meanR,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

theorem root_sum {K:Type*} [Fintype K] (a b:K→ℝ) (ha:∀i,0≤a i) (hb:∀i,0≤b i) :
    ∑j,Real.sqrt (a j*b j)≤Real.sqrt ((∑j,a j)*(∑j,b j)) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (a j)) (fun j => Real.sqrt (b j))
  simp_rw [Real.sq_sqrt (ha _),Real.sq_sqrt (hb _),←Real.sqrt_mul (ha _)] at cs
  exact Real.le_sqrt_of_sq_le cs

theorem bias (G:Graph V) (S:Finset V) :
    ‖meanC (graphSign G)‖≤rho (rank (crossMap (graphMatrix G) S)) := by
  have h := signed_graph_cut G S (fun _ => 1) (fun _ => 1)
  simpa [second,meanR] using h

def minRank [Nonempty J] (G:Graph V) (t:J→Term V) :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => rank (crossMap (graphMatrix G) (t j).side))

theorem sum_correlation [Nonempty J] (G:Graph V) (t:J→Term V) :
    ‖meanC (fun z => graphSign G z*value t z)‖≤rho (minRank G t)*Real.sqrt (energyA t*energyB t) := by
  let C (j:J) := meanC (fun z => graphSign G z*(t j).first z*(t j).last z)
  let a (j:J) := second (t j).first
  let b (j:J) := second (t j).last
  let R := rho (minRank G t)
  have rp : 0≤R := by dsimp [R,rho]; positivity
  have term (j:J) : ‖C j‖≤R*Real.sqrt (a j*b j) := (signed_graph_cut G (t j).side (t j).left (t j).right).trans
    (mul_le_mul_of_nonneg_right (rho_mono (Finset.inf'_le _ (Finset.mem_univ j))) (Real.sqrt_nonneg _))
  have expand : meanC (fun z => graphSign G z*value t z)=∑j,C j := by
    dsimp [value,C]; simp_rw [Finset.mul_sum,←mul_assoc]; exact meanC_sum _
  rw [expand]
  calc
    _ ≤ ∑j,‖C j‖ := norm_sum_le _ _
    _ ≤ ∑j,R*Real.sqrt (a j*b j) := Finset.sum_le_sum (fun j _ => term j)
    _ = R*∑j,Real.sqrt (a j*b j) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (root_sum a b (fun _ => second_nonneg _) (fun _ => second_nonneg _)) rp

theorem approximation [Nonempty J] (G:Graph V) (t:J→Term V) :
    (1-rho (minRank G t))/2 ≤ error G t + rho (minRank G t)*Real.sqrt (energyA t*energyB t) := by
  let q := graphSign G
  let b := target G
  let S := value t
  let R := rho (minRank G t)
  let T := meanC (fun z => q z*b z)
  have normQ (z:Cube V) : ‖q z‖=1 := norm_sign _
  have phasePoint (z:Cube V) : q z-2*(q z*b z)=1 := by
    by_cases zero:quadratic G (asBool z)=0 <;> norm_num [q,b,graphSign,sign,phase,target,zero]
  have eq : meanC q-2*T=1 := by
    dsimp [T,meanC]
    rw [←mul_div_assoc,←sub_div,Finset.mul_sum,←Finset.sum_sub_distrib]
    simp [phasePoint]
  have triangle := norm_sub_le (meanC q) (2*T)
  rw [eq,norm_one,norm_mul] at triangle
  have some:J := Classical.choice inferInstance
  have bnd : ‖meanC q‖≤R := (bias G (t some).side).trans (rho_mono (Finset.inf'_le _ (Finset.mem_univ some)))
  have errorBound : ‖meanC (fun z => q z*(b z-S z))‖≤error G t := by
    have h := meanC_norm (fun z => q z*(b z-S z))
    simpa [error,q,b,S,norm_mul,norm_sign,graphSign,norm_sub_rev] using h
  have recombine : meanC (fun z => q z*(b z-S z))+meanC (fun z => q z*S z)=T := by
    dsimp [T,meanC]; rw [←add_div,←Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro z _; ring
  have separate := norm_add_le (meanC (fun z => q z*(b z-S z))) (meanC (fun z => q z*S z))
  rw [recombine] at separate
  have main := sum_correlation G t
  change ‖meanC (fun z => q z*S z)‖≤R*_ at main
  change (1-R)/2≤error G t+R*_
  norm_num at triangle
  linarith only [triangle,bnd,separate,errorBound,main]

end Paper7.NormalBarrier.Fourier

#print axioms Paper7.NormalBarrier.Fourier.approximation

import Paper7.NormalBarrierCutRank
import Paper7.NormalBarrierCorrelation

/-! Uniform configurations of the whole graph correspond exactly to
independent side configurations. Multiplication by either local phase
has modulus one, including when arbitrary complex factors are used. -/

noncomputable section
namespace Paper7.NormalBarrier.Fourier
open scoped BigOperators
open DNNF Crossing QuadraticVerifier
variable {V:Type} [Fintype V] [LinearOrder V]

def split (S:Finset V) : Cube V ≃ Cube S×Cube ↥(Sᶜ:Finset V) where
  toFun z := (fun i => z i.val,fun i => z i.val)
  invFun t v := if h:v∈S then t.1 ⟨v,h⟩ else t.2 ⟨v,Finset.mem_compl.mpr h⟩
  left_inv z := by funext i; by_cases h:i∈S <;> simp [h]
  right_inv p := by
    rcases p with ⟨a,b⟩
    apply Prod.ext
    · funext i; simp [i.property]
    · funext i; simp [Finset.mem_compl.mp i.property]

theorem meanC_comp {X Y:Type*} [Fintype X] [Fintype Y] (e:X≃Y) (f:Y→ℂ) :
    meanC (fun x => f (e x))=meanC f := by rw [meanC,meanC,Equiv.sum_comp e f,Fintype.card_congr e]

theorem meanR_comp {X Y:Type*} [Fintype X] [Fintype Y] (e:X≃Y) (f:Y→ℝ) :
    meanR (fun x => f (e x))=meanR f := by rw [meanR,meanR,Equiv.sum_comp e f,Fintype.card_congr e]

theorem mean_left {A B:Type*} [Fintype A] [Fintype B] [Nonempty B] (f:A→ℝ) :
    meanR (fun p:A×B => f p.1)=meanR f := by
  simp only [meanR,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ←Finset.mul_sum,Fintype.card_prod,Nat.cast_mul]
  rw [mul_comm (Fintype.card A:ℝ) (Fintype.card B:ℝ)]
  exact mul_div_mul_left _ _ (show (Fintype.card B:ℝ)≠0 by positivity)

theorem mean_right {A B:Type*} [Fintype A] [Nonempty A] [Fintype B] (f:B→ℝ) :
    meanR (fun p:A×B => f p.2)=meanR f := by
  have swap := meanR_comp (Equiv.prodComm A B) (fun p:B×A => f p.1)
  exact swap.trans (mean_left f)

def sign (x:F) : ℂ := (phase x:ℤ)
theorem norm_sign (x:F) : ‖sign x‖=1 := by by_cases h:x=0 <;> simp [sign,phase,h]

def graphSign (G:Graph V) (z:Cube V) := sign (quadratic G (asBool z))
def target (G:Graph V) (z:Cube V) : ℂ := if quadratic G (asBool z)=0 then 0 else 1

theorem graph_sign_target (G:Graph V) (z:Cube V) : graphSign G z=1-2*target G z := by
  by_cases z0:quadratic G (asBool z)=0 <;> norm_num [graphSign,target,sign,phase,z0]

theorem twist_second {A:Type*} [Fintype A] (phasePart:A→F) (f:A→ℂ) :
    second (fun x => sign (phasePart x)*f x)=second f := by simp [second,norm_sign]

theorem signed_graph_cut (G:Graph V) (S:Finset V) (f:Cube S→ℂ) (g:Cube ↥(Sᶜ:Finset V)→ℂ) :
    ‖meanC (fun z => graphSign G z*f ((split S z).1)*g ((split S z).2))‖≤
      rho (rank (crossMap (graphMatrix G) S))*Real.sqrt
        (second (fun z => f ((split S z).1))*second (fun z => g ((split S z).2))) := by
  let M := crossMap (graphMatrix G) S
  let a := localQ (graphMatrix G) S
  let b := localQ (graphMatrix G) Sᶜ
  let left (x:Cube S) := sign (a x)*f x
  let right (y:Cube ↥(Sᶜ:Finset V)) := sign (b y)*g y
  let h (p:Cube S×Cube ↥(Sᶜ:Finset V)) := (character p.2 (M p.1):ℂ)*left p.1*right p.2
  have value (z:Cube V) : graphSign G z*f ((split S z).1)*g ((split S z).2)=h (split S z) := by
    dsimp [graphSign,sign,h,left,right,a,b,M,character,split]
    rw [graph_phase G S z]
    push_cast; ring
  have le := single_cut M left right
  change ‖meanC h‖≤_ at le
  simp only [left,right,twist_second] at le
  have l : second (fun z => f ((split S z).1))=second f :=
    (meanR_comp (split S) (fun p => ‖f p.1‖^2)).trans (mean_left (B := Cube ↥(Sᶜ:Finset V)) (fun x => ‖f x‖^2))
  have r : second (fun z => g ((split S z).2))=second g :=
    (meanR_comp (split S) (fun p => ‖g p.2‖^2)).trans (mean_right (A := Cube S) (fun y => ‖g y‖^2))
  simp only [value,meanC_comp,l,r]
  exact le

end Paper7.NormalBarrier.Fourier

#print axioms Paper7.NormalBarrier.Fourier.signed_graph_cut

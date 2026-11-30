import Paper7.NormalBarrierSelection
import Paper7.NormalBarrierTailMean

/-! The real entropy of the actual selector, including zero-mass
branches. Natural logarithms give an exact loss of one natural unit. -/

noncomputable section
namespace Paper7.NormalBarrier.Records
open scoped BigOperators
open DNNF Crossing

section Pick
variable {A J:Type} [Fintype A] [Fintype J] (ν:A→ℝ) (pick:A→J)

def pickMass (j:J) := mass ν (fun x => pick x=j)

theorem fiber_expectation (f:J→ℝ) : (∑x,ν x*f (pick x))=∑j,pickMass ν pick j*f j := by
  classical
  simp only [pickMass,mass,Finset.sum_mul]
  rw [Finset.sum_comm (γ := J)]
  apply Finset.sum_congr rfl; intro x _
  simp only [ind,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem pick_total (e:∑x,ν x=1) : ∑j,pickMass ν pick j=1 := by
  simpa using (fiber_expectation ν pick (fun _ => 1)).symm.trans (by simpa using e)

omit [Fintype J] in
theorem observed_mass (pos:∀x,0≤ν x) (a:A) (h:0<ν a) : 0<pickMass ν pick (pick a) := by
  have le := Finset.single_le_sum (f := fun x => ν x*ind (pick x=pick a))
    (fun x _ => mul_nonneg (pos _) (ind_nonneg _)) (Finset.mem_univ a)
  exact h.trans_le (by simpa [pickMass,mass,ind] using le)

def pickEntropy := -(∑j,pickMass ν pick j*Real.log (pickMass ν pick j))

end Pick
variable {V J:Type} [Fintype V] [DecidableEq V] [Fintype J] {G:Graph V}
    (r:J→ℕ) (C:∀j,Fin (r j)→Context G) (pick:(V→Bool)→J) (T:(V→Bool)→ℝ)

theorem entropy_bound {N:ℕ} {c:ℝ} (ν:(V→Bool)→ℝ) (ν0:∀z,0≤ν z) (total:∑z,ν z=1) (law:MenuBound G ν N c)
    (rankPos:∀j,0<r j) (balanced:∀j i,Balanced N (C j i).side)
    (actual:∀z,0<ν z→∃i,(C (pick z) i).low (T z) z) (posT:∀z,0<ν z→0<T z) :
    c-1≤(∑z,ν z*Real.log (T z))+(∑j,pickMass ν pick j*Real.log (r j))+pickEntropy ν pick := by
  let π₀ := pickMass ν pick
  let d (z:V→Bool) := c-cost r pick T π₀ z
  have tail (u:ℝ) (_:0≤u) : mass ν (fun z => u≤d z)≤Real.exp (-u) := by
    apply (mass_mono ν0 (Q := fun z => cost r pick T π₀ z≤c-u) _).trans
    · exact code_tail r C pick T π₀ ν ν0 law rankPos balanced actual posT
        (fun j => mass_nonneg ν0 _) (observed_mass ν pick ν0) (pick_total ν pick total).le u
    · intro z h; dsimp [d] at h; linarith
  have mean := mean_from_tail ν d ν0 tail
  dsimp [d,cost] at mean
  simp only [mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,total,one_mul] at mean
  rw [fiber_expectation ν pick (fun j => Real.log (r j)),fiber_expectation ν pick (fun j => Real.log (π₀ j))] at mean
  dsimp [pickEntropy,π₀] at *
  linarith

end Paper7.NormalBarrier.Records

#print axioms Paper7.NormalBarrier.Records.entropy_bound

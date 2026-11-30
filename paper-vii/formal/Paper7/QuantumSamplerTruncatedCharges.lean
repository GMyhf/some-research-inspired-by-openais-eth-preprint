import Paper7.QuantumSamplerAveragePrefixes
import Paper7.QuantumSamplerObservedCost
import Paper7.QuantumSamplerCostEnvelope

/-! A finite real-machine observable is dominated by the sum of the fair
prefixes on which the earlier clock certificate has yet to succeed. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open QuantumOneWay QuantumDyadic
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators Classical

theorem layers (x b:ℝ) (g a:ℕ→ℝ) (g0:∀s,0≤g s) (zero_one:∀s,a s=0 ∨ a s=1) (N:ℕ)
    (last:x≤b+g N) (earlier:∀s<N,a s=0→x≤b+g s):
    x≤b+g 0+∑s∈Finset.range N,g (s+1)*a s:=by
  induction N with
  | zero=>simpa using last
  | succ N ih=>
    rw [Finset.sum_range_succ]
    have nn (i):0≤g (i+1)*a i:=by rcases zero_one i with h|h <;>simp [h,g0]
    by_cases small:x≤b+g N
    · have h:=ih small (fun s hs=>earlier s (by omega))
      linarith [nn N]
    · have val:a N=1:=(zero_one N).resolve_left (fun h=>small (earlier N (by omega) h))
      rw [val,mul_one]
      have sum_:=Finset.sum_nonneg (s:=Finset.range N) (fun i _=>nn i)
      linarith [g0 0]

def horizon (z:CircuitInput) (N:ℕ):= (z.n+1)*(N+1)
def observable (timed:Bool) (D:Decider) (o:Fin D.k) (w:ℕ→Bool) (z:CircuitInput) (N:ℕ):ℕ:=
  if timed then spentTime D o w z N else spentSpace D o w z N
def marginalBill [GateTariff] (timed:Bool) (C e:ℕ) (z:CircuitInput):ℕ:=if timed then paidTotal C e z else 0
def costSample (timed:Bool) (D:Decider) (o:Fin D.k) (z:CircuitInput) (N:ℕ) (bs:List Bool):ℝ:=
  (observable timed D o (completion bs) z N:ℝ)

theorem prefix_finished [GateTariff] (D:Decider) (o:Fin D.k) (C e:ℕ) (run_:LocalBudget D o C e) (boot_:BootBudget D o C e)
    (z:CircuitInput) (w:List Bool) (s:ℕ) (room:z.n*s≤w.length) (clean:miss (law z (w.take (z.n*s)))=0):
    InBudget D o (completion w) z (instant C e z (z.n*s)) (peak C e z (z.n*s)):=by
  have h:=(budget_law D o C e run_ boot_ z (w.take (z.n*s))).2
  rw [List.length_take_of_le room,clean] at h
  unfold late at h;split at h
  next all_=>exact all_ _ (early_bits w _)
  next=>norm_num at h

theorem path_layers [GateTariff] (timed:Bool) (D:Decider) (o:Fin D.k) (C e:ℕ) (run_:LocalBudget D o C e) (boot_:BootBudget D o C e)
    (z:CircuitInput) (N:ℕ) (w:List Bool) (mem:w∈coins (horizon z N)):
    costSample timed D o z N w≤marginalBill timed C e z+(overhead C e z.file.length 0:ℝ)+
      ∑s∈Finset.range N,(overhead C e z.file.length (s+1):ℝ)*miss (law z (w.take (z.n*s))):=by
  let L:=z.file.length
  let a:=fun s=>miss (law z (w.take (z.n*s)))
  apply layers _ _ (fun s=>(overhead C e L s:ℝ)) a (fun s=>by positivity)
  · intro s;cases h:law z (w.take (z.n*s)) <;>simp [a,h,miss]
  · have h:=spent_bounded D o (completion w) z N
    have upper:N≤overhead C e L N:=by unfold overhead;omega
    cases timed <;> simp only [costSample,observable,marginalBill,Bool.false_eq_true,if_false,if_true,Nat.cast_zero,zero_add]
    · exact_mod_cast h.2.trans upper
    · exact_mod_cast (h.1.trans upper).trans (Nat.le_add_left _ _)
  · intro s hs clean
    have len:=QuantumDyadic.lengths (horizon z N) mem
    have room:z.n*s≤w.length:=by rw [len];exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
    have h:=observed D o (completion w) z _ _ N (prefix_finished D o C e run_ boot_ z w s room clean)
    have r:=rates C e z s
    cases timed <;> simp only [costSample,observable,marginalBill,Bool.false_eq_true,if_false,if_true,Nat.cast_zero,zero_add]
    · exact_mod_cast h.2.trans r.2
    · exact_mod_cast h.1.trans r.1
#print axioms path_layers
end Paper7.QuantumSamplingBranch
end

import Paper7.QuantumSamplerStoppedClock
import Paper7.QuantumSamplerBareBorn

/-! On any certified finite fair prefix, all extending streams finish
within the computed time and space. Consequently the fraction of
prefixes permitting a slower or larger real run has a geometric tail. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open QuantumDyadic QuantumFairPhysical QuantumCircuit QuantumOutputs QuantumSampler QuantumOneWay
open NativeDfsControl NativeDfsControl.Exchange NativeDfsControl.Exchange.Controller
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Filter Topology
open scoped Classical
def InBudget (D:Decider) (o:Fin D.k) (w:ℕ→Bool) (z:CircuitInput) (T S:ℕ):Prop:=
  ∃y j,Sufficient D o w (originalState D o z) (terminal D o y j) T S
def late (D:Decider) (o:Fin D.k) (z:CircuitInput) (T S:ℕ) (bs:List Bool):ℝ:=
  if ∀w,covers w 0 bs→InBudget D o w z T S then 0 else 1

theorem budget_law [GateTariff] (D:Decider) (o:Fin D.k) (C e:ℕ) (run_:LocalBudget D o C e) (boot_:BootBudget D o C e) (z:CircuitInput)
    (bs:List Bool):
    0≤late D o z (instant C e z bs.length) (peak C e z bs.length) bs ∧
    late D o z (instant C e z bs.length) (peak C e z bs.length) bs≤miss (law z bs):=by
  have all_:FullyRuns D o:=by
    intro p;obtain ⟨t,_,ret⟩:=run_ p;exact ⟨t,_,ret⟩
  have init:Initializes D o:=by
    intro q;obtain ⟨t,_,ret⟩:=boot_ q;exact ⟨t,_,ret⟩
  cases eq:law z bs with
  | none=>unfold late;split <;>simp [miss]
  | some y=>
    have word:=solved D o _ z all_ (entered D o init z) bs y eq
    have priced_:∀w,covers w 0 bs→InBudget D o w z (instant C e z bs.length) (peak C e z bs.length):=by
      intro w match_
      obtain ⟨j,hj,out⟩:=word w match_
      exact ⟨_,j,certified (begins D o C e run_ boot_ w z bs.length) out hj⟩
    simp only [late,if_pos priced_];norm_num [miss]

theorem price_tail [GateTariff] (D:Decider) (o:Fin D.k) (C e:ℕ) (run_:LocalBudget D o C e) (boot_:BootBudget D o C e)
    (z:CircuitInput) (s:ℕ):
    let k:=z.n*s
    avg k (late D o z (instant C e z k) (peak C e z k))≤min 1 ((z.n:ℝ)*(1/2:ℝ)^s):=by
  let k:=z.n*s
  let f:=late D o z (instant C e z k) (peak C e z k)
  let g:=fun bs=>miss (law z bs)
  have point (bs:List Bool) (mem:bs∈coins k):f bs≤g bs:=by
    have l:bs.length=k:=QuantumDyadic.lengths k mem
    simpa only [f,g,←l] using (budget_law D o C e run_ boot_ z bs).2
  have sum_:((coins k).map f).sum≤((coins k).map g).sum:=by
    have cmp (xs:List (List Bool)) (h:∀a∈xs,f a≤g a): (xs.map f).sum≤(xs.map g).sum:=by
      induction xs with
      | nil=>rfl
      | cons b xs ih=>
        simp only [List.map_cons,List.sum_cons]
        exact add_le_add (h _ List.mem_cons_self) (ih (fun x hx=>h x (List.mem_cons_of_mem _ hx)))
    exact cmp _ point
  have orig (bs:List Bool):law z bs=run (source z.gs z.x) bs:=(QuantumOneWay.original z.gs z.x bs).2
  have pos:0<QuantumSurd.value (QuantumSampler.total (source z.gs z.x)):=by rw [orig_height];positivity
  have dist:= (failure _ (positive_ z.gs z.x) pos s k (by rfl)).2
  have bounds:avg k f≤avg k g:=div_le_div_of_nonneg_right sum_ (by positivity)
  simp only [g,orig] at bounds
  exact bounds.trans dist
#print axioms price_tail
end Paper7.QuantumSamplingBranch
end

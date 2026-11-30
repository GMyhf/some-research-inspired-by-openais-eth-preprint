import Paper7.QuantumSamplerPhysicalRun
import Paper7.QuantumPhysicalTerminalUnique
import Paper7.QuantumOneWayStopping

/-! The finite local fair machine itself has the Born distribution.
The cylinder event quantifies over every infinite continuation; its
terminal file and random-head offset are read from the real machine. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open QuantumFairPhysical QuantumCircuit QuantumOutputs QuantumSampler QuantumOneWay
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Filter Topology
open scoped Classical

theorem covers_of_reads (w:ℕ→Bool) (off:ℕ) (s:List Bool) (h:∀j:Fin s.length,w (off+j.val)=s[j.val]):covers w off s:=by
  induction s generalizing off with
  | nil=>trivial
  | cons b s ih=>
    constructor
    · simpa using h ⟨0,by simp⟩
    · apply ih
      intro j
      have t:=h j.succ
      simpa only [Fin.val_succ,List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 j.val] using t

def completion (s:List Bool) (j:ℕ):Bool:=s[j]?.getD false
theorem realizes (s:List Bool):covers (completion s) 0 s:=by
  apply covers_of_reads
  intro j;simp [completion]

def cylinder (D:Decider) (o:Fin D.k) (root:PhysicalState D o) (bs result:List Bool):Prop:=
  ∀w,covers w 0 bs → ∃j≤bs.length,Emitted D o w root result j

def gains (D:Decider) (o:Fin D.k) (root:PhysicalState D o) (bs result:List Bool):ℝ:=
  if cylinder D o root bs result then 1 else 0

def law (z:CircuitInput) (bs:List Bool):= (controller (query z.gs z.x) z.n [] (initial z.gs) bs).2

def Started (D:Decider) (o:Fin D.k) (root:PhysicalState D o) (z:CircuitInput):Prop:=
  ∀w,Reached D o w root (.fresh_ (initFrame z)) 0
theorem solved (D:Decider) (o:Fin D.k) (root:PhysicalState D o) (z:CircuitInput)
    (running:FullyRuns D o) (start:Started D o root z) (bs:List Bool) (y:Bits z.n) (at_:law z bs=some y):
    cylinder D o root bs (measuredWord z.n y):=by
  intro w h
  have a:=physical_run D o w root running z.n (initFrame z) (by change 0+z.n=z.n;omega) bs 0 h (start w) y
  have res:(controller (query z.gs z.x) z.n [] (query z.gs z.x []) bs).2=some y:=by
    rw [QuantumMassStage.first_];exact at_
  simpa only [Nat.zero_add,List.nil_append] using a res

theorem measured_injective (n:ℕ):Function.Injective (measuredWord n):=by
  intro y v e
  rw [measured_basis,measured_basis] at e
  exact (bits n).injective (List.ofFn_inj.mp e)

theorem squeeze (D:Decider) (o:Fin D.k) (root:PhysicalState D o) (z:CircuitInput)
    (run_:FullyRuns D o) (start:Started D o root z) (bs:List Bool) (y:Bits z.n):
    payoff y (law z bs)≤gains D o root bs (measuredWord z.n y) ∧
    gains D o root bs (measuredWord z.n y)≤payoff y (law z bs)+miss (law z bs):=by
  cases e:law z bs with
  | none=>by_cases h:cylinder D o root bs (measuredWord z.n y) <;>simp [gains,payoff,miss,h]
  | some v=>
    have hv:=solved D o root z run_ start bs v e
    by_cases same:v=y
    · subst v;simp [gains,hv,payoff,miss]
    · have no:¬cylinder D o root bs (measuredWord z.n y):=by
        intro h
        obtain ⟨a,_,av⟩:=hv (completion bs) (realizes bs)
        obtain ⟨b,_,by_⟩:=h (completion bs) (realizes bs)
        exact same (measured_injective z.n (emitted_unique D o _ root _ _ _ _ av by_).1)
      simp [gains,no,payoff,miss,same]

theorem physical_born (D:Decider) (o:Fin D.k) (root:PhysicalState D o) (z:CircuitInput)
    (run_:FullyRuns D o) (start:Started D o root z) (y:Bits z.n):
    Tendsto (fun k=>avg k (fun bs=>gains D o root bs (measuredWord z.n y))) atTop
      (𝓝 (QuantumMarginal.prob z.gs z.x (bits z.n y))):=by
  have original:=born z.gs z.x y
  have vanish:=almost_sure z.gs z.x
  have upper:=original.add vanish
  rw [add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le original upper
  · intro k;exact avg_le k _ _ (fun bs=>(squeeze D o root z run_ start bs y).1)
  · intro k;dsimp only;rw [←avg_add]
    exact avg_le k _ _ (fun bs=>(squeeze D o root z run_ start bs y).2)
#print axioms physical_born
end Paper7.QuantumSamplingBranch
end

import Paper7.CountingBitDriver

/-! Starting from one original raw input, the same finite controller
visits every index down to zero, accumulates all oracle responses on
one physical tape, halts, and produces the original integer count. -/
namespace Paper7.CircuitLanguages.Relativized.CountBits.Driver
open Counter Counter.Streams

def stack (_m : Pr) (x : ReductionLanguages.Input) (A : Word→Bool) (j : ℕ) :=
  (List.range j).map (fun i=>A (CountBits.address x i))

theorem traversed (m : Pr) (x : ReductionLanguages.Input) (A : Word→Bool) (j : ℕ) (out : Word) (e : ℕ)
    (reach : (machine m).execute A 0 ((machine m).initial x) e=active x ((CountBank.start x.1 j).atPC (beginPC m)) out) :
    ∃t≤spent m x (j+1),(machine m).execute A e (active x ((CountBank.start x.1 j).atPC (beginPC m)) out) t=
      active x ((CountBank.start x.1 0).atPC (endPC m)) (stack m x A (j+1)++out) := by
  let R := machine m
  induction j generalizing e out with
  | zero=>
    obtain ⟨v,le,run⟩ := reached m x A 0 out e reach
    refine ⟨v,by simp [spent];omega,?_⟩
    exact run
  | succ j ih=>
    let b := A (CountBits.address x (j+1))
    let S := active x ((CountBank.start x.1 (j+1)).atPC (beginPC m)) out
    let Z := active x ((CountBank.start x.1 (j+1)).atPC (endPC m)) (b::out)
    let N := active x ((CountBank.start x.1 j).atPC (beginPC m)) (b::out)
    obtain ⟨v,price,call⟩ := reached m x A (j+1) out e reach
    have hop : R.execute A e S (v+1)=N := by
      rw [Machine.execute_add]
      apply (congrArg (fun a=>R.execute A (e+v) a 1) call).trans
      exact decreases m x j (b::out) A (e+v)
    have source : R.execute A 0 (R.initial x) (e+(v+1))=N := by
      rw [Machine.execute_add,reach,Nat.zero_add];exact hop
    obtain ⟨u,rest,tail⟩ := ih (b::out) (e+(v+1)) source
    refine ⟨(v+1)+u,by change v+1+u ≤ issue m x (j+1)+1+spent m x (j+1);omega,?_⟩
    rw [Machine.execute_add]
    apply (congrArg (fun a=>R.execute A (e+(v+1)) a u) hop).trans
    have list : stack m x A (j+1)++b::out=stack m x A (j+1+1)++out := by
      have upper : stack m x A (j+1+1)=stack m x A (j+1)++[b] := by simp only [stack,List.range_succ,List.map_append,List.map_cons,List.map_nil,b]
      rw [upper,List.append_assoc];rfl
    exact tail.trans (congrArg (fun o=>active x ((CountBank.start x.1 0).atPC (endPC m)) o) list)

def fee (m : Pr) (x : ReductionLanguages.Input) := let k := m
  (2*x.1+1+1+CountBank.feeInit x.1 k+2)+spent m x ((x.1+2)^m+1)

theorem actual (m : Pr) (x : ReductionLanguages.Input) (A : Word→Bool) :
    let R := machine m
    let T := (x.1+2)^m
    ∃t≤fee m x,let C := R.execute A 0 (R.initial x) t
      R.command C=.halt ∧ C=active x ((CountBank.start x.1 0).atPC (endPC m)) (stack m x A (T+1)) := by
  let T := (x.1+2)^m
  obtain ⟨e,bound,ready⟩ := CountController.start (I m) (W m) 10 (init_local m) x A (CountBank.start x.1 T) _
    (CountBank.prepared m x A)
  obtain ⟨u,price,end_⟩ := traversed m x A T [] e ready
  rw [List.append_nil] at end_
  have path : (machine m).execute A 0 ((machine m).initial x) (e+u)=active x ((CountBank.start x.1 0).atPC (endPC m)) (stack m x A (T+1)) := by
    rw [Machine.execute_add,Nat.zero_add]
    exact (congrArg (fun a=>(machine m).execute A e a u) ready).trans end_
  exact ⟨e+u,by exact Nat.add_le_add bound price,path ▸ stopped m x _,path⟩

#print axioms actual
end Paper7.CircuitLanguages.Relativized.CountBits.Driver

import Paper7.QuantumSamplerActualInitial

/-! The resident complementary word is always the true marginal of the
new prefix. Only its zero child requires a contraction at each depth. -/
noncomputable section
namespace Paper7.QuantumMassStage
open QuantumGates QuantumFrontier QuantumCircuit QuantumSampler QuantumSurd QuantumOutputs
theorem empty_lookup (F:QuantumSampler.Tree n):lookup F []=total F:=by cases F <;>rfl
theorem split_lookup (F:QuantumSampler.Tree n) (s:List Bool) (short:s.length<n):
    add (lookup F (s++[false])) (lookup F (s++[true]))=lookup F s:=by
  induction F generalizing s with
  | leaf=>omega
  | @split k A B ih jh=>
    cases s with
    | nil=>change add (lookup A []) (lookup B [])=add (total A) (total B);rw [empty_lookup,empty_lookup]
    | cons b s=>
      have less:s.length<k:=by simpa using short
      cases b with
      | false=>exact ih s less
      | true=>exact jh s less
theorem next_original (gs:List (Gate n)) (x:Basis n) (s:List Bool) (short:s.length<n) (b:Bool):
    next b (query gs x s) (query gs x (s++[false]))=query gs x (s++[b]):=by
  cases b with
  | false=>rfl
  | true=>
    simp only [next,if_true,original_query]
    rw [←split_lookup (source gs x) s short];exact sub_add .. 
theorem first_ (gs:List (Gate n)) (x:Basis n):query gs x []=QuantumOutputs.initial gs:=by
  rw [original_query,QuantumOutputs.initial_root gs x,empty_lookup]
theorem fits (gs:List (Gate n)) (x:Basis n) (s:List Bool) (j:Fin 4):
    (coords (query gs x s) j).natAbs<2^(QuantumTrialSource.budget gs+1):=by
  have a:=QuantumTrialSource.local_size gs x s false;have b:=QuantumTrialSource.local_size gs x s true
  have t:0<2^(QuantumTrialSource.budget gs):=Nat.two_pow_pos _
  simp only [QuantumComparison.data_,Bool.false_eq_true,if_false,if_true] at a b
  rw [pow_succ];fin_cases j <;>simp [coords] <;>omega
def live (gs:List (Gate n)) (x:Basis n) (s bs:List Bool):Stage:=
  let H:=QuantumTrialSource.budget gs;let p:=query gs x s;let a:=query gs x (s++[false])
  ⟨H,H+1,H+1,p,a,bs,fits gs x s,fits gs x (s++[false]),QuantumTrialSource.local_size gs x s,QuantumTrialSource.local_size gs x (s++[false])⟩
theorem retained (gs:List (Gate n)) (x:Basis n) (s bs:List Bool) (short:s.length<n) (b:Bool):
    nums ((live gs x s bs).H+1) (next b (live gs x s bs).p (live gs x s bs).a)=
      nums (QuantumTrialSource.budget gs+1) (query gs x (s++[b])):=by rw [←next_original gs x s short b];rfl
#print axioms retained
end Paper7.QuantumMassStage
end

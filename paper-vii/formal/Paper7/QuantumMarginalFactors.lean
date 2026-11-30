import Paper7.QuantumActiveWires
import Mathlib.Algebra.Star.BigOperators

/-! Factor the sum over all basis outcomes into the actual final
single-wire tensors. The two copies retain independent internal edge
assignments even though each unmeasured output is identified. -/
noncomputable section
namespace Paper7.QuantumNetwork
open QuantumCyclotomic QuantumGates QuantumSegments QuantumFrontier QuantumCircuit QuantumMarginal
open scoped Classical BigOperators
abbrev Internal (gs:List (Gate n)):=Fin (4*stages gs)→Bool
def allowedBit (J:Finset (Fin n)) (z:Basis n) (i:Fin n) (b:Bool):Prop:=i∈J→b=z i
def pairTerm (gs:List (Gate n)) (x:Basis n) (s t:Internal gs) (i:Fin n) (b:Bool):ℂ:=
  value (wire gs x (extend s) i b)*star (value (wire gs x (extend t) i b))
def permitted (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (s t:Internal gs) (i:Fin n) (b:Bool):ℂ:=
  if allowedBit J z i b then pairTerm gs x s t i b else 0
def rootFactor (gs:List (Gate n)) (x:Basis n) (s t:Internal gs):ℂ:=
  score (prepared gs x).1 (extend s)*star (score (prepared gs x).1 (extend t))
theorem allowed_product (gs:List (Gate n)) (x z y:Basis n) (J:Finset (Fin n)) (s t:Internal gs):
    rootFactor gs x s t*(∏i,permitted gs x z J s t i (y i))=
      if allowed J z y then score (compile gs 0 (start x) y) (extend s)*star (score (compile gs 0 (start x) y) (extend t)) else 0:=by
  classical
  by_cases h:allowed J z y
  · rw [if_pos h,score_ends,score_ends,star_mul,star_prod]
    have eq (i:Fin n):permitted gs x z J s t i (y i)=pairTerm gs x s t i (y i):=if_pos (h i)
    simp_rw [eq];unfold rootFactor pairTerm;rw [Finset.prod_mul_distrib];ring
  · rw [if_neg h];simp only [allowed,not_forall] at h;obtain ⟨i,hi,ne⟩:=h
    have bad:¬allowedBit J z i (y i):=fun e=>ne (e hi)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show permitted gs x z J s t i (y i)=0 from if_neg bad),mul_zero]
theorem double_ (gs:List (Gate n)) (x y:Basis n):
    (∑s:Internal gs,∑t:Internal gs,score (compile gs 0 (start x) y) (extend s)*star (score (compile gs 0 (start x) y) (extend t)))=value (outcome gs x y):=by
  simp_rw [←Finset.mul_sum];rw [←Finset.sum_mul,←star_sum,original_sum,outcome,value_mul,value_conj]
theorem permute {S T Y:Type} [Fintype S] [Fintype T] [Fintype Y] (f:S→T→Y→ℂ):
    (∑s,∑t,∑y,f s t y)=∑y,∑s,∑t,f s t y:=by
  have h (s:S):(∑t,∑y,f s t y)=∑y,∑t,f s t y:=Finset.sum_comm
  simp_rw [h];exact Finset.sum_comm
theorem original_factors (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):
    (∑s:Internal gs,∑t:Internal gs,rootFactor gs x s t*∏i,∑b:Bool,permitted gs x z J s t i b)=value (projected gs x z J):=by
  classical
  simp_rw [Fintype.prod_sum,Finset.mul_sum,allowed_product]
  rw [projected,val_sum,permute];apply Finset.sum_congr rfl;intro y _
  by_cases h:allowed J z y
  · simp only [if_pos h,double_]
  · simp [h]
theorem local_measured (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (s t:Internal gs) (i:Fin n) (hi:i∈J):
    (∑b:Bool,permitted gs x z J s t i b)=pairTerm gs x s t i (z i):=by simp [permitted,allowedBit,hi]
theorem local_quiet (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (s t:Internal gs) (i:Fin n)
    (inactive:i∉support gs) (unmeasured:i∉J):(∑b:Bool,permitted gs x z J s t i b)=
      ∑b:Bool,value ((prepared gs x).2.mat i b (x i))*star (value ((prepared gs x).2.mat i b (x i))):=by
  simp [permitted,allowedBit,unmeasured,pairTerm,scalar _ _ _ _ inactive]
#print axioms original_factors
#print axioms local_quiet
end Paper7.QuantumNetwork
end

import Paper7.AlgebraPermissionUniversalRight
import Paper7.AlgebraSourceCNFGraph

/-! The two spin factors of a real old edge are contracted against the
same Boolean column. Hard equality at its identity matrix recovers the
ordinary CNF contraction, including the sum over declared variables. -/
namespace Paper7.PermissionUniversalSoft
open Finset FinitePrecision NativePackets NativeCauchy MeshRatio SourceHost SourceFormula
open DefinitionalCNF CNFCloning
open scoped BigOperators Classical
variable {R S V U:Type} [CommRing R] [CommRing S]

def kernel (c:R):Matrix Bool Bool R:=fun a x=>if a then (if x then c else 0) else 1-(if x then c else 0)
def edge (c:R):Matrix Bool Bool R:=kernel c*(kernel c).transpose

theorem entries (c:R):edge c false false=1+(1-c)^2 ∧ edge c true true=c^2 ∧
    edge c false true=c*(1-c) ∧ edge c true false=c*(1-c):=by
  simp [edge,kernel,Matrix.mul_apply,pow_two];ring_nf;simp

theorem edge_one:edge (1:R)=1:=by ext a b;cases a <;> cases b <;> simp [edge,kernel,Matrix.mul_apply]

theorem maps (φ:R→+*S) (c:R) (a b:Bool):φ (edge c a b)=edge (φ c) a b:=by
  cases a <;> cases b <;> simp [edge,kernel,Matrix.mul_apply]

variable [Fintype U]
abbrev Weights (U R:Type):=(U×Bool→Bool)→R

noncomputable def soft (W:Weights U R) (Q:Matrix Bool Bool R):R:=∑z,W z*∏e,Q (z (e,false)) (z (e,true))
noncomputable def hard (W:Weights U R):R:=∑s:U→Bool,W (fun e=>s e.1)

theorem shared (W:Weights U R) (c:R):
    (∑z,W z*(∑s:U→Bool,∏e,kernel c (z (e,false)) (s e)*kernel c (z (e,true)) (s e)))=soft W (edge c):=by
  unfold soft;apply sum_congr rfl;intro z _;congr 1
  change (∑s:U→Bool,∏e,kernel c (z (e,false)) (s e)*kernel c (z (e,true)) (s e))=
    ∏e,∑b:Bool,kernel c (z (e,false)) b*kernel c (z (e,true)) b
  simpa only [Fintype.piFinset_univ] using (prod_univ_sum (fun _:U=>univ) (fun e b=>kernel c (z (e,false)) b*kernel c (z (e,true)) b)).symm

theorem identity (W:Weights U R):soft W 1=hard W:=by
  unfold soft hard
  rw [←(twoSides U).symm.sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl;intro x _
  rw [sum_eq_single x]
  · have he:(twoSides U).symm (x,x)=fun e=>x e.1:=by funext ⟨u,b⟩;cases b <;> rfl
    simp [he,Matrix.one_apply]
  · intro y _ hy
    obtain ⟨u,hu⟩:=Function.ne_iff.mp hy
    have zero:(∏e:U,(1:Matrix Bool Bool R) (x e) (y e))=0:=prod_eq_zero (mem_univ u) (by simp [Ne.symm hu])
    change W _*(∏e:U,(1:Matrix Bool Bool R) (x e) (y e))=0;rw [zero,mul_zero]
  · simp

theorem mapped (φ:R→+*S) (W:Weights U R) (Q:Matrix Bool Bool R):
    φ (soft W Q)=soft (fun z=>φ (W z)) (fun a b=>φ (Q a b)):=by simp [soft,map_sum,map_mul,map_prod]

theorem scale (W:Weights U R) (s:R) (Q:Matrix Bool Bool R):soft W (fun a b=>s*Q a b)=s^(Fintype.card U)*soft W Q:=by
  rw [soft,soft,mul_sum];apply sum_congr rfl;intro z _;rw [prod_mul_distrib];simp [mul_left_comm]

variable [Fintype V] [DecidableEq V]
noncomputable def formula (F:CNF V):Weights (Position F) ℤ:=fun z=>∏v,physicalTable F (fun _ _=>(1:ℤ)) v (fun e=>z e.val)

omit [DecidableEq V] in
theorem count (F:CNF V):soft (formula F) 1=(Fintype.card {z:V→Bool // Holds F z}:ℤ):=by
  rw [identity]
  change original (sideOwner F) (physicalTable F (fun _ _=>(1:ℤ)))=_
  rw [tensor_value,CNFPortNetwork.models_sum];simp

#print axioms shared
#print axioms identity
#print axioms count
end Paper7.PermissionUniversalSoft

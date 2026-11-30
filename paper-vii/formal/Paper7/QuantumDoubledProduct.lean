import Paper7.QuantumDoubledTopology

/-! The two colour classes on each copy multiply to the chronological
gate and segment product. Only the final segment factors remain; their
values use the actual new equality-edge bits. -/
noncomputable section
namespace Paper7.QuantumDoubled
open QuantumCyclotomic QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumTerminal
open scoped Classical BigOperators
theorem oriented_mul (b:Bool) (x y:ℂ):orient b x*orient b y=orient b (x*y):=by cases b <;>simp [orient]
theorem oriented_prod {I:Type} [Fintype I] (b:Bool) (f:I→ℂ):(∏i,orient b (f i))=orient b (∏i,f i):=by cases b <;>simp [orient,star_prod]
theorem row_split (gs:List (Gate n)) (x z:Basis n) (f:Row gs x z→ℂ):
    (∏i,f i)=(∏j:Fin (sizeB gs x),f (earlier gs x z j))*(∏i:Fin n,f (index gs x z i)):=by
  rw [←(split_ gs x z).symm.prod_comp f,Fintype.prod_sum_type];simp only [QuantumTerminal.first,QuantumTerminal.last]
theorem before_ (gs:List (Gate n)) (x z:Basis n) (j:Fin (sizeB gs x)):split_ gs x z (earlier gs x z j)=.inl j:=by
  rw [←QuantumTerminal.first,Equiv.apply_symm_apply]
theorem end_ (gs:List (Gate n)) (x z:Basis n) (i:Fin n):split_ gs x z (index gs x z i)=.inr i:=by
  rw [←QuantumTerminal.last,Equiv.apply_symm_apply]
theorem layer (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (s:Edge gs J→Bool) (b:Bool):
    (∏i:Row gs x z,lvalue gs x z J (.inl (i,b)) s)*(∏i:Row gs x z,rvalue gs x z J (i,b) s)=
      orient b (score (prepared gs x).1 (extend (oldBits b s)))*∏i,endValue gs x z J i b s:=by
  rw [row_split gs x z (fun i=>lvalue gs x z J (.inl (i,b)) s),
    row_split gs x z (fun i=>rvalue gs x z J (i,b) s)]
  simp only [lvalue,rvalue,earlier_tensor,final_tensor,halfValue,before_,end_,value_one]
  have os:orient b 1=1:=by cases b <;>simp [orient]
  rw [os,Finset.prod_const_one,mul_one,←mul_assoc]
  apply congrArg (·*∏i,endValue gs x z J i b s)
  rw [←Finset.prod_mul_distrib]
  let ps:=(prepared gs x).1
  have point (j:Fin (sizeB gs x)):
      orient b (value (halfValue true ps[j.val] (extend (oldBits b s))))*
          orient b (value (halfValue false ps[j.val] (extend (oldBits b s))))=
        orient b (value (tensor ps[j.val] (extend (oldBits b s)))):=by rw [oriented_mul,product]
  change (∏j:Fin (sizeB gs x),orient b (value (halfValue true ps[j.val] (extend (oldBits b s))))*
    orient b (value (halfValue false ps[j.val] (extend (oldBits b s)))))=_
  simp_rw [point];rw [oriented_prod];apply congrArg (orient b)
  change (∏j:Fin ps.length,value (tensor ps[j.val] (extend (oldBits b s))))=score ps _
  rw [←List.prod_ofFn,List.ofFn_getElem_eq_map ps (fun q=>value (tensor q (extend (oldBits b s))))];rfl
#print axioms layer
end Paper7.QuantumDoubled
end

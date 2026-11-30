import Paper7.QuantumMarginalFactors

/-! The two copies have distinct internal edges. For each active,
unmeasured final wire there are two more distinct edges and one binary
equality tensor. All other final outputs use the original fixed
measurement or a numerical single-wire scalar. -/
noncomputable section
namespace Paper7.QuantumNetwork
open QuantumCyclotomic QuantumGates QuantumFrontier QuantumCircuit QuantumMarginal
open scoped Classical BigOperators
abbrev OpenWire (gs:List (Gate n)) (J:Finset (Fin n)):=↥(free gs J)
abbrev OtherWire (gs:List (Gate n)) (J:Finset (Fin n)):={i:Fin n // i∉free gs J}
def equality (a b:Bool):ℂ:=if a=b then 1 else 0
theorem identify {I:Type} [Fintype I] (a b:I→Bool):
    (∏i,equality (a i) (b i))=if a=b then 1 else 0:=by
  by_cases h:a=b
  · subst b;simp [equality]
  · obtain ⟨i,hi⟩:=Function.ne_iff.mp h;rw [if_neg h];exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
def twoOutputs (gs:List (Gate n)) (x:Basis n) (J:Finset (Fin n)) (s t:Internal gs) (a b:OpenWire gs J→Bool):ℂ:=
  (∏i:OpenWire gs J,value (wire gs x (extend s) i.val (a i)))*
    (∏i:OpenWire gs J,star (value (wire gs x (extend t) i.val (b i))))*
    (∏i:OpenWire gs J,equality (a i) (b i))
def remaining (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (s t:Internal gs) (i:OtherWire gs J):ℂ:=
  if i.val∈J then pairTerm gs x s t i.val (z i.val)
  else ∑b:Bool,value ((prepared gs x).2.mat i.val b (x i.val))*star (value ((prepared gs x).2.mat i.val b (x i.val)))
theorem distinct_outputs (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (s t:Internal gs):
    (∑a:OpenWire gs J→Bool,∑b:OpenWire gs J→Bool,twoOutputs gs x J s t a b)=
      ∏i:OpenWire gs J,∑b:Bool,permitted gs x z J s t i.val b:=by
  have each (a:OpenWire gs J→Bool):
      (∑b:OpenWire gs J→Bool,twoOutputs gs x J s t a b)=∏i:OpenWire gs J,pairTerm gs x s t i.val (a i):=by
    simp only [twoOutputs,identify,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,pairTerm,Finset.prod_mul_distrib]
  simp_rw [each];rw [Fintype.prod_sum];apply Finset.sum_congr rfl;intro a _
  apply Finset.prod_congr rfl;intro i _
  have free_:i.val∉J:=(Finset.mem_sdiff.mp i.property).2
  simp [permitted,allowedBit,free_]
theorem others (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (s t:Internal gs) (i:OtherWire gs J):
    remaining gs x z J s t i=∑b:Bool,permitted gs x z J s t i.val b:=by
  unfold remaining;split
  · next h=>exact (local_measured _ _ _ _ _ _ _ h).symm
  · next h=>have inactive:i.val∉support gs:=fun e=>i.property (Finset.mem_sdiff.mpr ⟨e,h⟩)
            exact (local_quiet _ _ _ _ _ _ _ inactive h).symm
def doubled (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (s t:Internal gs) (a b:OpenWire gs J→Bool):ℂ:=
  rootFactor gs x s t*(∏i:OtherWire gs J,remaining gs x z J s t i)*twoOutputs gs x J s t a b
theorem contraction_ (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):
    (∑s,∑t,∑a,∑b,doubled gs x z J s t a b)=value (projected gs x z J):=by
  rw [←original_factors]
  apply Finset.sum_congr rfl;intro s _;apply Finset.sum_congr rfl;intro t _
  simp only [doubled,←Finset.mul_sum,others]
  rw [distinct_outputs gs x z J s t]
  let f:=fun i=>∑b:Bool,permitted gs x z J s t i b
  have divide_:(∏i:OpenWire gs J,f i.val)*(∏i:OtherWire gs J,f i.val)=∏i,f i:=by
    convert Fintype.prod_subtype_mul_prod_subtype (fun i=>i∈free gs J) f using 1
    have e:Finset.Subtype.fintype (free gs J)=Subtype.fintype (fun i=>i∈free gs J):=Subsingleton.elim _ _
    rw [e]
  change rootFactor gs x s t*(∏i:OtherWire gs J,f i.val)*(∏i:OpenWire gs J,f i.val)=rootFactor gs x s t*∏i,f i
  rw [←divide_];ac_rfl
abbrev Edge (gs:List (Gate n)) (J:Finset (Fin n)):=((Fin (4*stages gs))⊕Fin (4*stages gs))⊕(OpenWire gs J×Bool)
theorem count (gs:List (Gate n)) (J:Finset (Fin n)):Fintype.card (Edge gs J)=wires gs J:=by simp [Edge,wires,OpenWire];ring
def ket (u:Edge gs J→Bool):Internal gs:=fun i=>u (.inl (.inl i))
def bra (u:Edge gs J→Bool):Internal gs:=fun i=>u (.inl (.inr i))
def endKet (u:Edge gs J→Bool) (i:OpenWire gs J):Bool:=u (.inr (i,false))
def endBra (u:Edge gs J→Bool) (i:OpenWire gs J):Bool:=u (.inr (i,true))
def assignment (gs:List (Gate n)) (J:Finset (Fin n)):
    (Edge gs J→Bool)≃(Internal gs×Internal gs)×((OpenWire gs J→Bool)×(OpenWire gs J→Bool)) where
  toFun u:=((ket u,bra u),(endKet u,endBra u))
  invFun v:=fun e=>match e with | .inl (.inl i)=>v.1.1 i | .inl (.inr i)=>v.1.2 i | .inr (i,false)=>v.2.1 i | .inr (i,true)=>v.2.2 i
  left_inv u:=by funext e;rcases e with (i|j)|⟨i,b⟩ <;>first | rfl | cases b <;>rfl
  right_inv v:=by rcases v with ⟨⟨a,b⟩,⟨c,d⟩⟩;rfl
theorem actual_edges (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):
    (∑u:Edge gs J→Bool,doubled gs x z J (ket u) (bra u) (endKet u) (endBra u))=value (projected gs x z J):=by
  let f:=fun v:(Internal gs×Internal gs)×((OpenWire gs J→Bool)×(OpenWire gs J→Bool))=>doubled gs x z J v.1.1 v.1.2 v.2.1 v.2.2
  rw [show (∑u:Edge gs J→Bool,doubled gs x z J (ket u) (bra u) (endKet u) (endBra u))=∑v,f v from Equiv.sum_comp (assignment gs J) f]
  simp only [f,Fintype.sum_prod_type];exact contraction_ gs x z J
#print axioms actual_edges
#print axioms count
end Paper7.QuantumNetwork
end

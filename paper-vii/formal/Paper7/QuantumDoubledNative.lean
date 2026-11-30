import Paper7.QuantumDoubledProduct

/-! The full native bipartite contraction is the original marginal
numerator. The equality vertices, separate ket/bra ports, quiet-wire
summation and actual measurement boundary all occur in its local tables. -/
noncomputable section
namespace Paper7.QuantumDoubled
open QuantumCyclotomic QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumTerminal QuantumMarginal
open scoped Classical BigOperators
theorem partition (gs:List (Gate n)) (J:Finset (Fin n)) (f:Fin n→ℂ):
    (∏i,f i)=(∏j:OpenWire gs J,f j.val)*(∏j:OtherWire gs J,f j.val):=by
  symm
  convert Fintype.prod_subtype_mul_prod_subtype (fun i=>i∈free gs J) f using 1
  have e:Finset.Subtype.fintype (free gs J)=Subtype.fintype (fun i=>i∈free gs J):=Subsingleton.elim _ _
  rw [e]
theorem quiet_factors (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (s:Edge gs J→Bool) (i:OtherWire gs J):
    endValue gs x z J i.val false s*endValue gs x z J i.val true s=remaining gs x z J (ket s) (bra s) i:=by
  have out:i.val∉free gs J:=i.property
  by_cases used:i.val∈J
  · simp only [endValue,dif_neg out,if_pos used,remaining,orient,Bool.false_eq_true,if_false,if_true,pairTerm];rfl
  · simp only [endValue,dif_neg out,if_neg used,remaining,Bool.false_eq_true,if_false,if_true,mul_one]
theorem open_factors (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (s:Edge gs J→Bool) (i:OpenWire gs J):
    endValue gs x z J i.val false s*endValue gs x z J i.val true s=
      value (wire gs x (extend (ket s)) i.val (endKet s i))*star (value (wire gs x (extend (bra s)) i.val (endBra s i))):=by
  simp only [endValue,dif_pos i.property,orient,Bool.false_eq_true,if_false,if_true];rfl
theorem boundary (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (s:Edge gs J→Bool):
    (∏i,endValue gs x z J i false s)*(∏i,endValue gs x z J i true s)*(∏j:OpenWire gs J,lvalue gs x z J (.inr j) s)=
      (∏i:OtherWire gs J,remaining gs x z J (ket s) (bra s) i)*twoOutputs gs x J (ket s) (bra s) (endKet s) (endBra s):=by
  rw [←Finset.prod_mul_distrib,partition gs J]
  simp_rw [open_factors,quiet_factors];rw [Finset.prod_mul_distrib]
  change _=((∏i:OtherWire gs J,remaining gs x z J (ket s) (bra s) i)*((_*_)*∏j:OpenWire gs J,lvalue gs x z J (.inr j) s))
  ac_rfl
theorem rows_ (f:Row gs x z×Bool→ℂ):(∏p,f p)=(∏j,f (j,false))*(∏j,f (j,true)):=by
  simp only [Fintype.prod_prod_type,Fintype.prod_bool,Finset.prod_mul_distrib];ac_rfl
theorem at_ (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (s:Edge gs J→Bool):
    (∏p,lvalue gs x z J p s)*(∏p,rvalue gs x z J p s)=doubled gs x z J (ket s) (bra s) (endKet s) (endBra s):=by
  let L:=fun b:Bool=>∏j:Row gs x z,lvalue gs x z J (.inl (j,b)) s
  let R:=fun b:Bool=>∏j:Row gs x z,rvalue gs x z J (j,b) s
  let Q:=∏j:OpenWire gs J,lvalue gs x z J (.inr j) s
  let T:=fun b:Bool=>∏j,endValue gs x z J j b s
  let P:=fun b:Bool=>orient b (score (prepared gs x).1 (extend (oldBits b s)))
  have lr (b:Bool):L b*R b=P b*T b:=layer gs x z J s b
  have endValues:=boundary gs x z J s
  change T false*T true*Q=_ at endValues
  rw [Fintype.prod_sum_type,rows_ (fun p=>lvalue gs x z J (.inl p) s),rows_ (fun p=>rvalue gs x z J p s)]
  change (L false*L true*Q)*(R false*R true)=_
  calc
    _=(L false*R false)*(L true*R true)*Q:=by ring
    _=(P false*P true)*(T false*T true*Q):=by rw [lr,lr];ring
    _=_:=by rw [endValues];change rootFactor gs x (ket s) (bra s)*(_*_)=_;rw [doubled];ring
theorem original (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):
    NativeNetwork.contraction (net gs x z J)=value (projected gs x z J):=by
  rw [←actual_edges];unfold NativeNetwork.contraction
  exact Finset.sum_congr (by ext;simp) (fun s _=>at_ gs x z J s)
#print axioms original
end Paper7.QuantumDoubled
end

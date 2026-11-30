import Paper7.CircuitBlocksLocalStandardFile

namespace Paper7.CircuitBlocks.Boundary.NoInterface
open SharedCircuit TruthCNF BlockEntry
open scoped BigOperators

variable (O:Owners w g b) (p:Program (Gate (Fin w)) g) (zero:interfaces O p=0)
include zero

theorem empty_pins:IsEmpty (chain O p).Pin:=Fintype.card_eq_zero_iff.mp ((actual_pins O p).trans zero)

theorem empty_ports:IsEmpty (placement O p).Port:=⟨fun q=>(empty_pins O p zero).false (⟨q,0⟩:(chain O p).Pin)⟩

theorem no_private_export (i:Fin w):(placement O p).exportInput i=false:=
  Bool.eq_false_iff.mpr (fun h=>(empty_ports O p zero).false (.inl ⟨i,h⟩))

theorem no_gate_export (i:Fin g):(placement O p).exportGate i=false:=
  Bool.eq_false_iff.mpr (fun h=>(empty_ports O p zero).false (.inr ⟨i,h⟩))

def classified:(Fin w)≃((j:Fin b)×(placement O p).Priv j) where
  toFun i:=⟨O.primary i,i,no_private_export O p zero i,rfl⟩
  invFun x:=x.2.val
  left_inv _:=rfl
  right_inv v:=by rcases v with ⟨j,i,hi,eq⟩;change O.primary i=j at eq;subst j;rfl

theorem hidden_sum:(∑j:Fin b,hidden O p j)=w:=by
  have eq:=Fintype.card_congr (classified O p zero)
  rw [Fintype.card_fin,Fintype.card_sigma] at eq
  simpa only [(dimensions O p _).2] using eq.symm

theorem nonoutput (o:Fin g) (j:Fin b) (other:O.gate o≠j) (a:(placement O p).Port→Bool):
    (placement O p).entry p o a j=2^hidden O p j:=by
  classical
  let P:=placement O p
  have all (x:P.Priv j→Bool):P.Patch p o a j x:=by
    refine ⟨?_,fun h=>(other h).elim⟩;intro i _ h
    exact False.elim (Bool.noConfusion ((no_gate_export O p zero i).symm.trans h))
  let e:{x:P.Priv j→Bool // P.Patch p o a j x}≃(P.Priv j→Bool):=
    ⟨Subtype.val,fun x=>⟨x,all x⟩,fun _=>rfl,fun _=>rfl⟩
  change Nat.card {x:P.Priv j→Bool // P.Patch p o a j x}=_
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,(dimensions O p j).2]

theorem output_only (o:Fin g) (Y:Fin (arity O p (O.gate o))→Bool):
    Nat.card {x:Fin w→Bool // p.run (Gate.value x) o=true}=
      2^(w-hidden O p (O.gate o))*amount O p (O.gate o) o Y:=by
  classical
  let P:=placement O p;let j:=O.gate o
  let a:P.Port→Bool:=fun _=>false
  letI:IsEmpty P.Port:=empty_ports O p zero
  have comb:=P.contraction p o (legal O p)
  have one:(∏u:Fin b,P.entry p o a u)=Nat.card {x:Fin w→Bool // p.run (Gate.value x) o=true}:=by
    rw [←comb];symm
    apply Finset.sum_eq_single a
    · intro u _ ne;exact (ne (Subsingleton.elim u a)).elim
    · intro absent;exact (absent (Finset.mem_univ a)).elim
  let s:=Finset.univ.erase j
  have others:(∏u∈s,P.entry p o a u)=2^(∑u∈s,hidden O p u):=by
    rw [←Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl;intro u hu
    exact nonoutput O p zero o u (Ne.symm (Finset.mem_erase.mp hu).1) a
  have partition:(∑u∈s,hidden O p u)+hidden O p j=w:=(Finset.sum_erase_add _ _ (Finset.mem_univ j)).trans (hidden_sum O p zero)
  have value:P.entry p o a j=amount O p j o Y:=by
    let P':=placement O p;let v:=fun q:(chain O p).incidence j=>Y (portOrder O p j q)
    have ea:P'.pad p j (point O p j v)=a:=funext (fun i=>(empty_ports O p zero).false i |>.elim)
    change P'.entry p o a j=((P'.entry p o (P'.pad p j (point O p j v)) j:ℤ)).toNat
    rw [ea];rfl
  rw [←one,←Finset.prod_erase_mul _ _ (Finset.mem_univ j),others,value,show ∑u∈s,hidden O p u=w-hidden O p j from by omega]

theorem arity_zero (j:Fin b):arity O p j=0:=by
  letI:IsEmpty ((chain O p).incidence j):=⟨fun q=>(empty_pins O p zero).false q.val⟩
  exact (dimensions O p j).1.symm.trans Fintype.card_eq_zero

end Paper7.CircuitBlocks.Boundary.NoInterface
#print axioms Paper7.CircuitBlocks.Boundary.NoInterface.output_only


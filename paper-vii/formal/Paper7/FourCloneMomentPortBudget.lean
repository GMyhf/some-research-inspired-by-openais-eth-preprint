import Paper7.FourCloneMomentReadLift
import Paper7.FourCloneMomentPin
import Paper7.FourCloneMomentUnused

/-! Every retained column port is a different physical input wire.
Every nontrivial nonnegative unary weight is one of the incoming
last-slot ports, at most one per true packet. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open NativeNetwork NativePackets
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] (σ:V→Bool) {a B d r:ℕ}
    (F:Packing (network G regular R σ) a B) (O:Ownership F d r) (g:Fin r)
abbrev Ports:=(v:OldColumns.Old F O g)×OldColumns.Port v.val
def wireInjection:Ports G regular σ F O g↪Wire G where
  toFun z:=z.2.val
  inj':=by
    rintro ⟨⟨v,pv⟩,⟨e,he⟩⟩ ⟨⟨w,pw⟩,⟨f,hf⟩⟩ s
    change e=f at s;subst f;cases he;cases hf;rfl
def activePorts:Finset (Ports G regular σ F O g):=Finset.univ.filter (fun z=>selectedCol G regular σ F O g z.1 z.2)
theorem limited:(activePorts G regular σ F O g).card≤B:=by
  let A:=activePorts G regular σ F O g;let wire:=wireInjection G regular σ F O g
  let seat:A→Fin B:=fun e=>(F.colWire.symm (wire e.val)).1
  have shifted(e:A):Routing.last_ F (wire e.val):=selected_last G regular σ F O g e.val.1 e.val.2 (Finset.mem_filter.mp e.property).2
  have unique:Function.Injective seat:=by
    intro i j s;apply Subtype.ext;apply wire.injective
    exact at_most_one G regular σ F (shifted i) (shifted j) s
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective seat unique
def bitCoordinates:((v:OldColumns.Old F O g)→OldColumns.Port v.val→Bool)≃(Ports G regular σ F O g→Bool) where
  toFun x j:=x j.1 j.2
  invFun y v e:=y ⟨v,e⟩
  left_inv _:=rfl
  right_inv _:=rfl
theorem bit_count:Fintype.card ((v:OldColumns.Old F O g)→OldColumns.Port v.val→Bool)≤2^Fintype.card (Wire G):=by
  rw [Fintype.card_congr (bitCoordinates G regular σ F O g),Fintype.card_fun,Fintype.card_bool]
  apply Nat.pow_le_pow_right (by decide);exact Fintype.card_le_of_injective _ (wireInjection G regular σ F O g).injective
def factor (z:Ports G regular σ F O g):ℕ:=if z∈activePorts G regular σ F O g then 2^(2*2^a) else 1
theorem all_factors:(∏z,factor G regular σ F O g z)≤(2^(2*2^a))^B:=by
  unfold factor
  simp only [Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_const]
  exact Nat.pow_le_pow_right (Nat.two_pow_pos _) (limited G regular σ F O g)
theorem bound_weight (x:(v:OldColumns.Old F O g)→OldColumns.Port v.val→Bool):
    (∏v,natWeight G regular σ F O g v (x v))≤(2^(2*2^a))^B:=by
  apply le_trans _ (all_factors G regular σ F O g)
  rw [Fintype.prod_sigma]
  apply Finset.prod_le_prod (fun _ _=>Nat.zero_le _);intro v _
  unfold natWeight
  have zero:(colAccept G regular σ v.val (OldColumns.extend (N:=network G regular R σ) v.val (x v))).toNat≤1:=by cases colAccept G regular σ v.val _ <;>decide
  apply (Nat.mul_le_mul_right _ zero).trans;rw [one_mul]
  apply Finset.prod_le_prod (fun _ _=>Nat.zero_le _);intro e _
  by_cases hit:selectedCol G regular σ F O g v e
  · have mem:(⟨v,e⟩:Ports G regular σ F O g)∈activePorts G regular σ F O g:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩
    have price:=Kernel.binomial_size a
    have pos:=Nat.two_pow_pos (2*2^a)
    simp only [factor,mem,if_true,hit,true_and];split <;> omega
  · have out:(⟨v,e⟩:Ports G regular σ F O g)∉activePorts G regular σ F O g:=fun h=>hit (Finset.mem_filter.mp h).2
    simp [hit,factor,out]
theorem baseline_fit:baseNat G regular σ F O g≤2^Fintype.card (Wire G)*(2^(2*2^a))^B:=by
  rw [baseNat,←Columns.baseline]
  calc _≤∑_x:(v:OldColumns.Old F O g)→OldColumns.Port v.val→Bool,(2^(2*2^a))^B:=
         Finset.sum_le_sum (fun x _=>bound_weight G regular σ F O g x)
       _≤_:=by simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] using
                 Nat.mul_le_mul_right ((2^(2*2^a))^B) (bit_count G regular σ F O g)
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.baseline_fit

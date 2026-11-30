import Paper7.BackdoorPhysicalSparseLeaf
import Paper7.CircuitBlocksLocalVerdict

namespace Paper7.QuadraticVerifier.BackdoorCount.Branches
open Explicit Explicit.Scan LeafSource CircuitLanguages.Relativized CircuitBlocks.Boundary.BlockEntry RankReduction
open scoped BigOperators

def pick (B:Support n) (j:ℕ):Support n:=B.filter (fun i=>j.testBit (CompactRank.count (memAt B) i.val))
theorem inside (B:Support n) (j:ℕ):pick B j⊆B:=Finset.filter_subset ..
theorem selected (B:Support n) (j:ℕ) (i:Fin n):i∈pick B j ↔ i∈B ∧ j.testBit (CompactRank.count (memAt B) i.val)=true:=Finset.mem_filter

def order (B:Support n):Fin (2^B.card)≃↥B.powerset where
  toFun i:=⟨pick B i.val,Finset.mem_powerset.mpr (inside B i.val)⟩
  invFun z:=(digitOrder B.card).symm (fun i=>decide ((B.orderIsoOfFin rfl i).val∈z.val))
  left_inv i:=by
    apply (digitOrder B.card).injective;rw [Equiv.apply_symm_apply];funext a
    let elm:=B.orderIsoOfFin rfl a
    have num:CompactRank.count (memAt B) elm.val.val=a.val:=by
      rw [original_rank B elm.val elm.property];exact congrArg Fin.val ((B.orderIsoOfFin rfl).symm_apply_apply a)
    change decide (elm.val∈pick B i.val)=i.val.testBit a.val
    apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,selected,num,and_iff_right elm.property]
  right_inv z:=by
    apply Subtype.ext;ext a
    let f:=fun i:Fin B.card=>decide ((B.orderIsoOfFin rfl i).val∈z.val)
    let k:=(digitOrder B.card).symm f;have hb:z.val⊆B:=Finset.mem_powerset.mp z.property
    change a∈pick B k.val ↔ a∈z.val;rw [selected]
    by_cases in_:a∈B
    · let i:Fin B.card:=(B.orderIsoOfFin rfl).symm ⟨a,in_⟩
      have pos:=original_rank B a in_;change CompactRank.count (memAt B) a.val=i.val at pos
      have num:=congrFun ((digitOrder B.card).apply_symm_apply f) i
      have restore:((B.orderIsoOfFin rfl) i).val=a:=congrArg Subtype.val ((B.orderIsoOfFin rfl).apply_symm_apply ⟨a,in_⟩)
      change k.val.testBit i.val=decide (((B.orderIsoOfFin rfl) i).val∈z.val) at num
      rw [and_iff_right in_,pos,num,restore,decide_eq_true_eq]
    · simp only [in_,false_and,false_iff];exact fun h=>in_ (hb h)

theorem summed (B:Support n) (f:Support n→ℕ):
    ∑j∈Finset.range (2^B.card),f (pick B j)=∑z∈B.powerset,f z:=by
  rw [←Fin.sum_univ_eq_sum_range (fun j=>f (pick B j))]
  change (∑i:Fin (2^B.card),f (order B i).val)=_
  rw [(order B).sum_comp (fun z=>f z.val)]
  exact Finset.sum_coe_sort ..

def tally (L:BackdoorCount.Input n r) (B:Support n) (j:ℕ):ℕ:=∑i∈Finset.range j,(fiber L B (pick B i)).card
def fee (L:BackdoorCount.Input n r) (B:Support n) (j:ℕ):ℕ:=∑i∈Finset.range j,2^Physical.Relay.degreeRank (leaf L B (pick B i))

theorem total (L:BackdoorCount.Input n r) (B:Support n):tally L B (2^B.card)=(accepted L).card:=by
  have cover:(accepted L:Set (X n)).MapsTo (fun x=>ones x∩B) (↑B.powerset:Set (Support n)):=fun _ _=>Finset.mem_powerset.mpr Finset.inter_subset_right
  exact (summed B (fun z=>(fiber L B z).card)).trans (Finset.card_eq_sum_card_fiberwise cover).symm

theorem total_fee (L:BackdoorCount.Input n r) (B:Support n):fee L B (2^B.card)=∑z∈B.powerset,2^Physical.Relay.degreeRank (leaf L B z):=
  summed B (fun z=>2^Physical.Relay.degreeRank (leaf L B z))

theorem bound (L:BackdoorCount.Input n r) (B:Support n) (j:ℕ) (h:j≤2^B.card):tally L B j≤2^n:=by
  have stop:(accepted L).card≤2^n:=(Finset.card_le_univ _).trans_eq (card_cube n)
  have monotone:tally L B j≤tally L B (2^B.card):=Finset.sum_le_sum_of_subset (Finset.range_mono h)
  exact monotone.trans ((total L B).le.trans stop)

theorem leaf_width (L:BackdoorCount.Input n r) (B z:Support n) (hz:z⊆B) (small:Low L B):
    let g:=Physical.Relay.residual (leaf L B z)
    (fiber L B z).card<2^(g.1+1) ∧ g.1≤n:=by
  let qs:=compactRows L B z;let a:=leaf L B z;let g:=Physical.Relay.residual a
  have rank:=(Physical.Relay.size_bounds qs a).1
  have before:Bᶜ.card≤n:=by simpa using Finset.card_le_univ Bᶜ
  have same:=(Physical.Relay.source qs a).2.2.2
  have eq:(zeroSet qs).card=(fiber L B z).card:=by simpa only [Fintype.card_coe] using Fintype.card_congr (branchEquiv L B z hz small)
  have bound_:(zeros g.2.get).card≤2^g.1:=(Finset.card_le_univ _).trans_eq (card_cube g.1)
  exact ⟨(eq.symm.trans same.symm ▸ bound_).trans_lt (Nat.pow_lt_pow_succ (by decide:1<2)),rank.trans before⟩

end Paper7.QuadraticVerifier.BackdoorCount.Branches
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Branches.total
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Branches.total_fee


import NativeDescriptorRightBank
import NativeBucketMeaning
import VariableLocalCall

namespace SharpETH.Compact.NativeDescriptorMonomials
open Paper7 NativeDfsControl.Files NativeDfsControl.Archive
open NativeHighTerm (mask)
open NativeBalancedBlock

theorem endpoint_origin {n : Nat} (ss : List (Finset (Fin n))) (base : Nat)
    (e : Nat × Fin n) (h : e∈NativeBucket.listFrom base ss) :
    ∃ i : Fin ss.length,e.1=base+i.val ∧ e.2∈ss.get i := by
  induction ss generalizing base with
  | nil => simp [NativeBucket.listFrom] at h
  | cons s ss ih =>
    unfold NativeBucket.listFrom at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨v,hv,p⟩ := List.mem_map.mp h
      subst e
      exact ⟨⟨0,by simp⟩,rfl,of_decide_eq_true (List.mem_filter.mp hv).2⟩
    · obtain ⟨i,h1,h2⟩ := ih (base+1) h
      refine ⟨i.succ,?_,h2⟩
      simpa only [Fin.val_succ,Nat.add_assoc,Nat.add_comm 1] using h1

theorem endpoint_right (a : NativeBucket.Job) (e : Nat × Fin a.q.n)
    (h : e∈rightGroupOrdered a) : e.2∈a.varsBlock.set := by
  obtain ⟨g,_,m⟩ := List.mem_flatMap.mp h
  let b : NativeBucket.Job := {a with g:=g.val}
  change e∈b.ordered at m
  obtain ⟨j,_,hj⟩ := endpoint_origin b.cells 0 e m
  let i : Fin b.q.rows.length := ⟨j.val,by simpa only [NativeBucket.cells_length] using j.isLt⟩
  have z : e.2∈b.cells[i.val]'(by rw [NativeBucket.cells_length];exact i.isLt) := hj
  exact ((NativeBucket.cell_membership b i e.2).mp z).2.1

def RightNonempty.v (a : RightNonempty) (r : Fin (rightGroupOrdered a.b).length) :
    Fin (a.more+1) :=
  let e := (rightGroupOrdered a.b).get r
  ⟨e.2.val-a.b.varsBlock.lo,by
    have t := endpoint_right a.b e (List.get_mem ..)
    have q : a.b.varsBlock.lo≤e.2.val ∧ e.2.val<a.b.varsBlock.hi := by
      simpa only [Block.set,Finset.mem_filter,Finset.mem_univ,true_and] using t
    rw [a.more_eq,block_size]
    omega⟩

theorem local_fiber_eq (a : RightNonempty) (i : Fin (a.more+1))
    (r : Fin (rightGroupOrdered a.b).length) :
    a.v r=i ↔ ((rightGroupOrdered a.b).get r).2.val=(a.row i).original := by
  let e := (rightGroupOrdered a.b).get r
  have t := endpoint_right a.b e (List.get_mem ..)
  have q : a.b.varsBlock.lo≤e.2.val ∧ e.2.val<a.b.varsBlock.hi := by
    simpa only [Block.set,Finset.mem_filter,Finset.mem_univ,true_and] using t
  rw [Fin.ext_iff]
  change e.2.val-a.b.varsBlock.lo=i.val ↔ e.2.val=a.b.varsBlock.lo+i.val
  omega

theorem plain_bank_bytes {w : Nat} (ts : List (Finset (Fin w))) :
    (MonomialScan.query ts ∅).bank=ts.flatMap (fun T=>mask T++[true]) := by
  unfold Query.bank NativeMoment.blocks
  change ((List.range ts.length).flatMap _) = _
  rw [← List.map_coe_finRange,List.flatMap_map]
  conv_rhs => rw [← List.finRange_map_get ts,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  simp [MonomialScan.query,Query.row,mask,i.isLt]

theorem right_bank_native (a : RightNonempty) :
    a.bank=(MonomialScan.query (VariableLocalCall.fibers a.v) ∅).bank := by
  rw [plain_bank_bytes]
  unfold RightNonempty.bank VariableLocalCall.fibers
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  unfold RightNonempty.word
  congr 1
  unfold VarSite.mask mask
  rw [List.ofFn_eq_map]
  change (rightGroupOrdered a.b).map _ = _
  conv_lhs => rw [← List.finRange_map_get (rightGroupOrdered a.b),List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply,Finset.mem_filter,Finset.mem_univ,true_and]
  exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using (local_fiber_eq a i r).symm)

/-- Byte-exact right static variable bank used by NativeGroupedVariable. -/
theorem true_right_bank : Computes (rightGroupRaw ∘ RightNonempty.b)
    (fun a=>(MonomialScan.query (VariableLocalCall.fibers a.v) ∅).bank) :=
  measured_fiber_bank.congr right_bank_native

#print axioms endpoint_right
#print axioms local_fiber_eq
#print axioms right_bank_native
#print axioms true_right_bank
end SharpETH.Compact.NativeDescriptorMonomials


import SharpFlowerIncidences
import PhysicalGreedyBudget

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.NativeDfsLeaf.MaskFile (mask size)
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

private theorem pair_len (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

theorem records_len {n : ℕ} (qs : List (Finset (Fin n))) :
    (records qs).length=qs.length*(2*n+1) := by
  induction qs with
  | nil => simp [records]
  | cons _ qs ih =>
    simp only [records,pair_len,bits,List.length_ofFn,ih,List.length_cons]
    rw [Nat.succ_mul qs.length (2*n+1)]
    omega

theorem packed_length {n : ℕ} (H : Finset (Fin n)) (c w acc : ℕ) (rows : List (Finset (Fin n))) :
    (frame H c w acc rows).length=2*n+2*c+2*w+rows.length*(2*n+1)+3 := by
  simp only [frame,pair_len,bits,List.length_ofFn,tally,List.length_replicate,size,records_len]
  omega

theorem live_len (q : Query) (j : ℕ) : (q.live j).length≤(q.live 0).length := by
  unfold Query.live
  simp only [packed_length,List.drop_zero,List.length_drop]
  have h := Nat.mul_le_mul_right (2*q.n+1) (Nat.sub_le q.rows.length j)
  omega

theorem one_clause_room (q : Query) (j : ℕ) (hj : j<q.rows.length) :
    (q.tick j).input.length≤(q.live 0).length+1 := by
  rw [(events q j hj).1,List.length_cons]
  exact Nat.succ_le_succ (live_len q j)

theorem visit_fee_bound (q : Query) (T : ℕ→ℕ) (Q : ℕ)
    (h : ∀ j<q.rows.length,T j≤Q) :
    spent q.live T q.rows.length ≤ q.rows.length*(72*((q.live 0).length+1)+28*Q+64) := by
  let B:= (q.live 0).length
  have one (j : ℕ) (hj : j<q.rows.length) : fee (q.live j) (q.live (j+1)) (T j) ≤ 72*(B+1)+28*Q+64 := by
    have x := live_len q j
    have y := live_len q (j+1)
    change (q.live j).length≤B at x
    change (q.live (j+1)).length≤B at y
    have t := h j hj
    unfold fee callPrice sweepTime width
    rw [source_length,source_length]
    simp only [List.length_cons]
    omega
  have all_ (n : ℕ) (hn : n≤q.rows.length) :
    spent q.live T n ≤ n*(72*(B+1)+28*Q+64) := by
    induction n with
    | zero => simp [spent]
    | succ n ih =>
      simp only [spent,List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
      rw [Nat.succ_mul n (72*(B+1)+28*Q+64)]
      exact Nat.add_le_add (ih (by omega)) (one n (by omega))
  exact all_ _ le_rfl

#print axioms live_len
#print axioms visit_fee_bound
end ETHSharpOuter.SparseDfs.Flower



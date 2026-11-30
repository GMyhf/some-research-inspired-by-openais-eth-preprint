import Paper7.NormalBarrierSparseWalshCITapeSeedSource

/-! The sparse outer modulus has degree the first power of three
strictly above the ambient width plus one. A bounded ordinary
loop multiplies a live unary accumulator by three until that
threshold is crossed, and then keeps it unchanged. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapeSeed
open Condenser NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

def outerState (v j:ℕ) := 3^(min j (outer v))
def outerCount (v:ℕ) := v+2
def outerFrame (v j:ℕ) := Files.pair (tally v) (Files.pair (tally j) (tally (outerState v j)))

theorem outer_steps (v:ℕ) : outer v≤outerCount v := Nat.succ_le_succ (Nat.log_le_self 3 (v+1))
theorem outer_step (v j:ℕ) :
    outerState v (j+1)=if v+1<outerState v j then outerState v j else 3*outerState v j := by
  by_cases room:j < outer v
  · have hi:j≤Nat.log 3 (v+1):=by unfold outer at room;omega
    have val:3^j≤v+1:=(Nat.pow_le_pow_right (by decide) hi).trans (Nat.pow_log_le_self 3 (by omega))
    simp only [outerState,Nat.min_eq_left room.le,Nat.min_eq_left room,if_neg (Nat.not_lt.mpr val),pow_succ']
  · have le:outer v≤j:=by omega
    have large:v+1<3^outer v:=Nat.lt_pow_succ_log_self (by decide) (v+1)
    simp only [outerState,Nat.min_eq_right le,Nat.min_eq_right (by omega : outer v≤j+1),if_pos large]

theorem outer_loop : N tally (fun v=>3^(outer v)) := by
  let row:=fun z:Σv,Fin (outerCount v)=>outerFrame z.1 z.2.val
  have step : Computes row (fun z=>decide (z.2.val+1=outerCount z.1)::outerFrame z.1 (z.2.val+1)) := by
    have input:Computes row row:=(copy row).computes
    have v:N row Sigma.fst:=input.first
    have j:N row (fun z=>z.2.val):=input.second.first
    have old:N row (fun z=>outerState z.1 z.2.val):=input.second.second
    have next:=plus j (const row 1)
    have more:=lt_ (plus v (const row 1)) old
    have bound:N row (fun z=>outerCount z.1):=plus v (const row 2)
    have select:=chooseN more old (mul (const row 3) old)
    apply ((equals next bound).append (v.both (next.both select))).congr;intro z
    simp only [List.cons_append,List.nil_append,outerFrame,outer_step,decide_eq_true_eq]
  have asset:Prints tally (fun v=>outerFrame v 0):=by
    apply ((copy tally).both ((constant tally []).both (constant tally [true]))).congr
    intro v;simp [outerFrame,outerState,tally]
  have result:Prints (fun v=>outerFrame v (outerCount v)) (fun v=>tally (3^outer v)):=by
    let y:=fun v=>outerFrame v (outerCount v)
    apply (copy y).second.second.congr;intro v
    change tally (outerState v (outerCount v))=_
    rw [outerState,Nat.min_eq_right (outer_steps v)]
  apply Loops.bounded tally _ outerCount outerFrame (fun _=>Nat.succ_pos _) 14 1 _ 2 1 _ asset result step
  · intro v j hj
    have cap:outerState v j≤3*(v+1):=(Nat.pow_le_pow_right (by decide:0<3) (Nat.min_le_right j (outer v))).trans (outer_bounds v).2
    change j≤v+2 at hj
    simp only [outerFrame,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,pow_one];omega
  · intro v;simp only [outerCount,tally,List.length_replicate,pow_one];omega

theorem original_outer : N Origin.source (fun p=>3^outer p.v) := padded_.then_ (outer_loop.reindex Origin.v)

end Paper7.NormalBarrier.SparseWalshCI.TapeSeed
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.original_outer


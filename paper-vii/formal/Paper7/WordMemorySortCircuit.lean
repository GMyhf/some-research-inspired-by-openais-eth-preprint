import Paper7.WordMemoryPermutation
import Paper7.WordSimulationInstructions

/-! Fan-in-two realization of every comparator layer, including both full
payload outputs and the generation of each shared comparison bit. -/
namespace Paper7.WordSimulation.Bitonic

open Arithmetic
open scoped BigOperators

def bank {I O : Type} : (n : ℕ) → (Fin n → Block I O) → Block I (Fin n × O)
  | 0,_ => .wire (fun z => Fin.elim0 z.1)
  | n+1,f => (Block.fork (f 0) (bank n (fun i => f i.succ))).project
      (fun z => Fin.cases (.inl z.2) (fun j => .inr (j,z.2)) z.1)

@[simp] theorem bank_run {I O : Type} (n : ℕ) (f : Fin n → Block I O) (a : I → Bool)
    (i : Fin n) (o : O) : (bank n f).run a (i,o) = (f i).run a o := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (fun k => f k.succ) j

@[simp] theorem bank_gates {I O : Type} (n : ℕ) (f : Fin n → Block I O) :
    (bank n f).gates = ∑ i, (f i).gates := by
  induction n with
  | zero => simp [bank,Block.gates]
  | succ n ih => simp only [bank,Block.gates_project,Block.gates,ih,Fin.sum_univ_succ]

def swap {I : Type} {w : ℕ} (l r : Fin w → I) : Block I (Bool × Fin w) :=
  let low := Block.muxVector (.inr ()) (Sum.inl ∘ l) (Sum.inl ∘ r)
  let high := Block.muxVector (.inr ()) (Sum.inl ∘ r) (Sum.inl ∘ l)
  (Extra.compare l r).thread ((Block.fork low high).project
    (fun z => if z.1 then .inr z.2 else .inl z.2))

theorem swap_gates {I : Type} {w : ℕ} (l r : Fin w → I) : (swap l r).gates ≤ 14*w+1 := by
  have bounded := Extra.compare_cost l r
  simp only [swap,Block.gates_thread,Block.gates_project,Block.gates,Block.gates_muxVector]
  omega

theorem swap_run {I : Type} {w : ℕ} (l r : Fin w → I) (a : I → Bool)
    (x y : Fin (2^w)) (hx : a ∘ l = bits (.ofFin x)) (hy : a ∘ r = bits (.ofFin y))
    (side : Bool) (j : Fin w) :
    (swap l r).run a (side,j) =
      bits (.ofFin (if side then max x y else min x y)) j := by
  have one (i : Fin w) := congrFun hx i
  have two (i : Fin w) := congrFun hy i
  simp only [Function.comp_apply] at one two
  have gate := Extra.compare_correct l r a
  rw [hx,hy,bitWord_bits,bitWord_bits] at gate
  change (Extra.compare l r).run a () = decide (x<y) at gate
  cases side <;> simp [swap,Block.run,Block.run_thread,gate,one,two]
  all_goals by_cases o : x<y
  all_goals first | simp [o,min_eq_left o.le,max_eq_right o.le]
                  | simp [o,min_eq_right (le_of_not_gt o),max_eq_left (le_of_not_gt o)]

abbrev Port (k w : ℕ) := Fin (slots k) × Fin w

def route {h : ℕ} (l r : Fin h → α) (i : Fin (h+h)) : α :=
  if hi : i.val<h then l ⟨i.val,hi⟩ else r ⟨i.val-h,by have := i.isLt; omega⟩

def Net.block (w : ℕ) : {k : ℕ} → Net k → Block (Port k w) (Port k w)
  | _,.id => .wire (fun z => z)
  | _,.seq a b => .seq (a.block w) (b.block w)
  | _,.half (k := k) a b =>
    let h := slots k
    let l := (a.block w).reindex (fun z => (z.1.castAdd h,z.2))
    let r := (b.block w).reindex (fun z => (z.1.addNat h,z.2))
    (Block.fork l r).project (fun z => route (fun j => .inl (j,z.2)) (fun j => .inr (j,z.2)) z.1)
  | _,.cross k =>
    let h := slots k
    let pairs := bank h (fun i => swap (fun j => (i.castAdd h,j)) (fun j => (i.addNat h,j)))
    pairs.project (fun z => route (fun i => (i,false,z.2)) (fun i => (i,true,z.2)) z.1)
  | _,.reverseRight k =>
    let h := slots k
    .wire (fun z => route (fun i => (i.castAdd h,z.2))
      (fun i => ((⟨h-1-i.val+h,by have := slots_pos k; change _ < h+h; omega⟩ : Fin (h+h)),z.2)) z.1)

theorem Net.block_gates {k : ℕ} (c : Net k) (w : ℕ) :
    (c.block w).gates ≤ c.comparators*(14*w+1) := by
  induction c with
  | id => simp [Net.block,Block.gates,Net.comparators]
  | reverseRight => simp [Net.block,Block.gates,Net.comparators]
  | seq a b ha hb =>
    simp only [Net.block,Block.gates,Net.comparators,Nat.add_mul]
    omega
  | half a b ha hb =>
    simp only [Net.block,Block.gates_project,Block.gates,Block.gates_reindex,Net.comparators,Nat.add_mul]
    omega
  | cross k =>
    simp only [Net.block,Block.gates_project,bank_gates,Net.comparators]
    apply le_trans (Finset.sum_le_sum (fun i _ => swap_gates _ _))
    simp

def stimulus (k w : ℕ) (x : ℕ → Fin (2^w)) (z : Port k w) : Bool :=
  bits (.ofFin (x z.1.val)) z.2

theorem Net.block_correct {k : ℕ} (c : Net k) (w : ℕ) (x : ℕ → Fin (2^w)) :
    (c.block w).run (stimulus k w x) = stimulus k w (c.run x) := by
  induction c generalizing x with
  | id => rfl
  | seq a b ha hb => change (b.block w).run ((a.block w).run _) = _; rw [ha,hb]; rfl
  | @half k a b ha hb =>
    let h := slots k
    funext z
    obtain ⟨i,j⟩ := z
    by_cases il : i.val<slots k
    · simp only [Net.block,Block.run_project,route,dif_pos il,Block.run,Sum.elim_inl,
        Block.run_reindex]
      change (a.block w).run (stimulus k w x) (⟨i.val,il⟩,j) = _
      rw [ha]
      change bits _ _ = bits (.ofFin (joinAt h _ _ i.val)) j
      rw [joinAt,if_pos il]
    · simp only [Net.block,Block.run_project,route,dif_neg il,Block.run,Sum.elim_inr,
        Block.run_reindex]
      change (b.block w).run (stimulus k w (fun z => x (z+h))) (⟨i.val-h,by have := i.isLt; change i.val<h+h at this; omega⟩,j) = _
      rw [hb]
      change bits _ _ = bits (.ofFin (joinAt h _ _ i.val)) j
      rw [joinAt,if_neg il]
  | cross k =>
    let h := slots k
    have comparison (e : Fin h) (s : Bool) (j : Fin w) :
        (swap (fun b => (e.castAdd h,b)) (fun b => (e.addNat h,b))).run (stimulus (k+1) w x) (s,j) =
          bits (.ofFin (if s then max (x e.val) (x (e.val+h)) else min (x e.val) (x (e.val+h)))) j := by
      apply swap_run
      · rfl
      · rfl
    funext z
    obtain ⟨i,j⟩ := z
    by_cases il : i.val<slots k
    · simp only [Net.block,Block.run_project,route,dif_pos il,bank_run]
      rw [comparison]
      change _ = bits (.ofFin (joinAt h _ _ i.val)) j
      rw [joinAt,if_pos il]
      rfl
    · simp only [Net.block,Block.run_project,route,dif_neg il,bank_run]
      rw [comparison]
      change _ = bits (.ofFin (joinAt h _ _ i.val)) j
      rw [joinAt,if_neg il]
      rfl
  | reverseRight k =>
    funext z
    obtain ⟨i,j⟩ := z
    by_cases il : i.val<slots k <;>
      simp [Net.block,route,il,Block.run,stimulus,Net.run,joinAt]

end Paper7.WordSimulation.Bitonic
#print axioms Paper7.WordSimulation.Bitonic.Net.block_correct
#print axioms Paper7.WordSimulation.Bitonic.Net.block_gates

import Paper7.NormalBarrierMajority
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card

/-! Tail-recursive traversal of finite fields via a supplied finite
numbering. The list in the specification is never built by scan. -/
namespace Paper7.NormalBarrier.Stream
open Finset
open scoped BigOperators
variable {A B S:Type}

def scan (step:S→A→S) (f:ℕ→A) (offset:ℕ) : ℕ→S→S
  | 0,s=>s
  | n+1,s=>scan step f (offset+1) n (step s (f offset))

theorem scan_eq (step:S→A→S) (f:ℕ→A) (offset n:ℕ) (s:S) :
    scan step f offset n s=(List.ofFn (fun i:Fin n=>f (offset+i.val))).foldl step s := by
  induction n generalizing offset s with
  | zero=>simp [scan]
  | succ n ih=>simp [scan,List.ofFn_succ,ih,Nat.add_comm,Nat.add_left_comm]

def run [Fintype A] [Nonempty A] (order:Fin (Fintype.card A)≃A) (f:A→B) (step:S→B→S) (s:S) : S :=
  scan step (fun j=>f (order ⟨j%Fintype.card A,Nat.mod_lt _ Fintype.card_pos⟩)) 0 (Fintype.card A) s

theorem run_eq [Fintype A] [Nonempty A] (order:Fin (Fintype.card A)≃A) (f:A→B) (step:S→B→S) (s:S) :
    run order f step s=(List.ofFn (fun i=>f (order i))).foldl step s := by
  rw [run,scan_eq]
  congr 1
  apply congrArg List.ofFn
  funext i;simp [Nat.mod_eq_of_lt i.isLt]

theorem count_sum [DecidableEq A] (k:ℕ) (f:Fin k→A) (a:A) :
    (List.ofFn f).count a=∑i,if f i=a then 1 else 0 := by
  induction k with
  | zero=>simp
  | succ k ih=>rw [List.ofFn_succ,List.count_cons,Fin.sum_univ_succ,ih];by_cases eq:f 0=a <;> simp [eq,Nat.add_comm]

theorem hits [Fintype A] [DecidableEq B] (order:Fin (Fintype.card A)≃A) (f:A→B) (v:B) :
    (List.ofFn (fun i=>f (order i))).count v=(univ.filter (fun x=>f x=v)).card := by
  rw [count_sum,Finset.card_filter]
  exact Equiv.sum_comp order (fun a=>if f a=v then 1 else 0)

def bump (n:ℕ) (b:Bool) := n+(if b then 1 else 0)
theorem sum_bits (L:List Bool) (n:ℕ) : L.foldl bump n=n+(L.map (fun b=>if b then 1 else 0)).sum := by
  induction L generalizing n with
  | nil=>simp
  | cons a l ih=>simp [ih,bump,Nat.add_assoc]

theorem run_bits [Fintype A] [Nonempty A] (order:Fin (Fintype.card A)≃A) (f:A→Bool) :
    run order f bump 0=∑a,if f a then 1 else 0 := by
  rw [run_eq,sum_bits,List.map_ofFn,List.sum_ofFn,Nat.zero_add]
  exact Equiv.sum_comp order (fun a=>if f a then 1 else 0)

end Paper7.NormalBarrier.Stream
#print axioms Paper7.NormalBarrier.Stream.run_bits

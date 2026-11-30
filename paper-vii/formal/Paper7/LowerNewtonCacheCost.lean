import Paper7.LowerNewtonAffineInputs
import Paper7.NewtonDenseRadix

/-! Sequential lookup for the cache of joint samples. Even a fresh linear
lookup for every output coordinate has polynomial cost in the actual number
of retained nodes and the binary coordinate lengths. -/

namespace Paper7.LowerNewton.FactorialSupport

open Paper7.FinitePrecision Paper7.DenseNewton
open scoped BigOperators

def compareBits : BitStream.Tape → BitStream.Tape → Work Bool
  | [],[] => ⟨true,1⟩
  | a::as,b::bs => let q := compareBits as bs; ⟨(a==b) && q.value,q.operations+3⟩
  | _,_ => ⟨false,1⟩

theorem compare_bits (a b : BitStream.Tape) :
    ((compareBits a b).value=true ↔ a=b) ∧ (compareBits a b).operations ≤ 3*a.length+1 := by
  induction a generalizing b with
  | nil => cases b <;> simp [compareBits]
  | cons a as ih =>
    cases b with
    | nil => simp [compareBits]
    | cons b bs =>
      obtain ⟨eq,c⟩ := ih bs
      simp [compareBits,eq]
      omega

def equalNode {last : Fin r → ℕ} (x y : ClosedBox last) : Work Bool :=
  let all := Work.collect fun i : Fin r =>
    let w := (last i).size
    let z := compareBits (BitStream.low w (x i).val []) (BitStream.low w (y i).val [])
    (⟨z.value,z.operations+2*w*(w+1)+1⟩ : Work Bool)
  ⟨all.value.toList.all id,all.operations+r+1⟩

def nodeFee (last : Fin r → ℕ) := (∑ i, (3*(last i).size+2+2*(last i).size*((last i).size+1)))+r+1

theorem equal_node {last : Fin r → ℕ} (x y : ClosedBox last) :
    ((equalNode x y).value=true ↔ x=y) ∧ (equalNode x y).operations≤nodeFee last := by
  have coord (i : Fin r) : BitStream.low (last i).size (x i).val [] = BitStream.low (last i).size (y i).val [] ↔ x i=y i := by
    constructor
    · intro h
      have hx := (Nat.le_of_lt_succ (x i).isLt).trans_lt (Nat.lt_size_self (last i))
      have hy := (Nat.le_of_lt_succ (y i).isLt).trans_lt (Nat.lt_size_self (last i))
      have v := congrArg (fun s => AddressArithmetic.readWord (last i).size s) h
      dsimp only at v
      rw [AddressArithmetic.read_low _ _ hx,AddressArithmetic.read_low _ _ hy] at v
      exact Fin.ext v
    · intro h; rw [h]
  constructor
  · simp [equalNode,Work.collect,(compare_bits ..).1,coord,funext_iff,Fin.forall_iff]
  · dsimp only [equalNode,nodeFee]
    rw [Work.collect_operations]
    apply Nat.add_le_add_right
    apply Nat.add_le_add_right
    apply Finset.sum_le_sum
    intro i _
    have h := (compare_bits (BitStream.low (last i).size (x i).val []) (BitStream.low (last i).size (y i).val [])).2
    simp only [BitStream.low_length,List.length_nil,Nat.add_zero] at h
    dsimp only
    omega

def search {last : Fin r → ℕ} (x : ClosedBox last) : List (ClosedBox last) → Work ℕ
  | [] => ⟨0,1⟩
  | y::ys =>
    let e := equalNode x y
    if e.value then ⟨0,e.operations+1⟩
    else let tail := search x ys; ⟨tail.value+1,e.operations+tail.operations+2⟩

theorem search_result {last : Fin r → ℕ} (x : ClosedBox last) (ys : List (ClosedBox last)) :
    (search x ys).value=ys.idxOf x ∧ (search x ys).operations≤1+ys.length*(nodeFee last+2) := by
  induction ys with
  | nil => simp [search]
  | cons y ys ih =>
    have node := equal_node x y
    by_cases h : x=y
    · subst y
      have same := node.1.mpr rfl
      simp [search,same]
      nlinarith
    · have diff : (equalNode x y).value=false := Bool.eq_false_iff.mpr fun yes => h (node.1.mp yes)
      simp [search,diff,ih.1,Ne.symm h]
      nlinarith [node.2,ih.2]

end Paper7.LowerNewton.FactorialSupport
#print axioms Paper7.LowerNewton.FactorialSupport.equal_node
#print axioms Paper7.LowerNewton.FactorialSupport.search_result

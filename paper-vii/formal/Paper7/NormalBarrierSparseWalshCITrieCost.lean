import Paper7.NormalBarrierSparseWalshCIPackets

/-! Actual node and key traversal counts on sparse tries. The bounds
include allocated forks and empty children, so computing a key list
is charged for every visited constructor and every prefixed key. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Trie
open QuadraticVerifier

def nodes : {n : ℕ}→Tree n→ℕ
  | _,.empty=>1
  | _,.leaf _=>1
  | _,.node a b=>1+nodes a+nodes b

def keyWork : {n : ℕ}→Tree n→ℕ
  | _,.empty=>1
  | _,.leaf _=>1
  | _,.node a b=>1+keyWork a+keyWork b+2*(keys a).length+(keys b).length

theorem key_cost (m : Tree n) : keyWork m≤nodes m+2*n*(keys m).length := by
  induction m with
  | empty=>simp [nodes,keys,keyWork]
  | leaf z=>simp [nodes,keys,keyWork]
  | @node n a b l r=>
    simp only [nodes,keys,keyWork,List.length_append,List.length_map]
    nlinarith only [l,r,Nat.zero_le (keys b).length]

theorem add_nodes (m : Tree n) (i : X n) (z : ℤ) : nodes (add n m i z)≤nodes m+2*n := by
  induction n with
  | zero=>cases m <;> simp [nodes,add]
  | succ n ih=>
    have parts : nodes (kids m).1+nodes (kids m).2≤nodes m+1 := by cases m <;> simp [nodes,kids];omega
    have l:=ih (kids m).1 (i ∘ Fin.succ)
    have r:=ih (kids m).2 (i ∘ Fin.succ)
    by_cases e:i 0=0 <;> simp only [add,e,if_true,if_false,nodes] <;> omega

theorem many_nodes {I : Type*} (key : I→X n) (value : I→ℤ) (m : Tree n) (xs : List I) :
    nodes (insertAll key value m xs)≤nodes m+2*n*xs.length := by
  induction xs with
  | nil=>simp [insertAll]
  | cons i xs ih=>
    have step_:=add_nodes (insertAll key value m xs) (key i) (value i)
    simp only [insertAll,List.length_cons,Nat.mul_add,Nat.mul_one];omega

theorem prune_nodes (m : Tree n) (k : ℕ) : nodes (prune m k)≤1+2*n*k :=
  (many_nodes ..).trans (by simp [nodes]; exact Nat.mul_le_mul_left _ (min_le_left ..))

def countedRead : (n:ℕ)→Tree n→X n→ℤ×ℕ
  | 0,m,_=>(base m,1)
  | n+1,m,i=>
    let v:=countedRead n (if i 0=0 then (kids m).1 else (kids m).2) (i ∘ Fin.succ)
    (v.1,v.2+1)

theorem read_price (m : Tree n) (i : X n) : countedRead n m i=(read n m i,n+1) := by
  induction n with | zero=>rfl | succ n ih=>simp only [countedRead,ih,read]

def countedAdd : (n:ℕ)→Tree n→X n→ℤ→Tree n×ℕ
  | 0,m,_,z=>(.leaf (base m+z),1)
  | n+1,m,i,z=>
    let p:=kids m
    if i 0=0 then
      let r:=countedAdd n p.1 (i ∘ Fin.succ) z
      (.node r.1 p.2,r.2+1)
    else
      let r:=countedAdd n p.2 (i ∘ Fin.succ) z
      (.node p.1 r.1,r.2+1)

theorem add_price (m : Tree n) (i : X n) (z : ℤ) : countedAdd n m i z=(add n m i z,n+1) := by
  induction n with
  | zero=>rfl
  | succ n ih=>by_cases e:i 0=0 <;> simp [countedAdd,add,e,ih]

end Paper7.NormalBarrier.SparseWalshCI.Trie
#print axioms Paper7.NormalBarrier.SparseWalshCI.Trie.key_cost
#print axioms Paper7.NormalBarrier.SparseWalshCI.Trie.prune_nodes
#print axioms Paper7.NormalBarrier.SparseWalshCI.Trie.add_price

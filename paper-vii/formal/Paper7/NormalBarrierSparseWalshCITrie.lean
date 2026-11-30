import Paper7.NormalBarrierSparseWalshCIThreshold
import Paper7.NormalBarrierQuotientShifts

/-! Sparse binary tries for both frequency records and compressed
buckets. Lookup and additive insertion inspect one head bit per level;
unallocated subtrees are represented by one empty constructor. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Trie
open QuadraticVerifier
open scoped BigOperators

inductive Tree : ℕ→Type
  | empty {n : ℕ} : Tree n
  | leaf (z : ℤ) : Tree 0
  | node {n : ℕ} (lo hi : Tree n) : Tree (n+1)

def kids : Tree (n+1)→Tree n×Tree n
  | .empty=>(.empty,.empty)
  | .node lo hi=>(lo,hi)
def base : Tree 0→ℤ
  | .empty=>0
  | .leaf z=>z
def read : (n : ℕ)→Tree n→X n→ℤ
  | 0,m,_=>base m
  | n+1,m,i=>let p:=kids m;read n (if i 0=0 then p.1 else p.2) (i ∘ Fin.succ)
def add : (n : ℕ)→Tree n→X n→ℤ→Tree n
  | 0,m,_,z=>.leaf (base m+z)
  | n+1,m,i,z=>
    let p:=kids m
    if i 0=0 then .node (add n p.1 (i ∘ Fin.succ) z) p.2
    else .node p.1 (add n p.2 (i ∘ Fin.succ) z)

theorem read_empty (i : X n) : read n .empty i=0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [read,kids,ite_self];exact ih _

theorem split_word {i j : X (n+1)} :
    i=j ↔ i 0=j 0 ∧ i ∘ Fin.succ=j ∘ Fin.succ := by
  constructor
  · rintro rfl;exact ⟨rfl,rfl⟩
  · rintro ⟨e,rest⟩
    funext k;exact Fin.cases e (fun v=>congrFun rest v) k

theorem read_add (m : Tree n) (i j : X n) (z : ℤ) :
    read n (add n m i z) j=read n m j+(if i=j then z else 0) := by
  induction n with
  | zero=>rw [if_pos (Subsingleton.elim i j)];rfl
  | succ n ih=>
    simp only [split_word (i:=i) (j:=j)]
    rcases field_zero_or_one (i 0) with a|a <;> rcases field_zero_or_one (j 0) with b|b <;>
      simp [add,read,a,b,kids,ih]

def keys : {n : ℕ}→Tree n→List (X n)
  | _,.empty=>[]
  | _,.leaf _=>[0]
  | _,.node lo hi=>(keys lo).map (Fin.cons 0)++(keys hi).map (Fin.cons 1)

theorem key_node (lo hi : Tree n) (i : X (n+1)) :
    i∈keys (.node lo hi) ↔ if i 0=0 then (i ∘ Fin.succ)∈keys lo else (i ∘ Fin.succ)∈keys hi := by
  have mem (z : F) (xs : List (X n)) :
      i∈xs.map (Fin.cons z) ↔ i 0=z ∧ (i ∘ Fin.succ)∈xs := by
    constructor
    · rintro h;obtain ⟨u,m,rfl⟩:=List.mem_map.mp h;exact ⟨rfl,m⟩
    · rintro ⟨eq,m⟩;exact List.mem_map.mpr ⟨_,m,by rw [←eq];exact Fin.cons_self_tail i⟩
  simp only [keys,List.mem_append,mem]
  rcases field_zero_or_one (i 0) with z|z <;> simp [z]

theorem represented (m : Tree n) (i : X n) (on_ : read n m i≠0) : i∈keys m := by
  induction m with
  | empty=>exact (on_ (read_empty i)).elim
  | leaf z=>simp [keys,Subsingleton.elim i 0]
  | node lo hi a b=>
    rw [key_node]
    by_cases e:i 0=0
    · rw [if_pos e];exact a _ (by simpa only [read,kids,if_pos e] using on_)
    · rw [if_neg e];exact b _ (by simpa only [read,kids,if_neg e] using on_)

theorem nodup (m : Tree n) : (keys m).Nodup := by
  induction m with
  | empty=>simp [keys]
  | leaf z=>simp [keys]
  | @node n lo hi a b=>
    have inj (z : F) : Function.Injective (@Fin.cons n (fun _=>F) z) := @Fin.cons_right_injective n (fun _=>F) z
    rw [keys,List.nodup_append]
    refine ⟨a.map (inj 0),b.map (inj 1),?_⟩
    intro i left j right eq
    obtain ⟨u,_,rfl⟩:=List.mem_map.mp left
    obtain ⟨v,_,rfl⟩:=List.mem_map.mp right
    have contra : (0:F)=1 := congrFun eq 0
    exact zero_ne_one contra

theorem key_add (m : Tree n) (i : X n) (z : ℤ) : (keys (add n m i z)).length≤(keys m).length+1 := by
  induction n with
  | zero=>cases m <;> simp [add,keys]
  | succ n ih=>
    have unit : (keys (kids m).1).length+(keys (kids m).2).length=(keys m).length := by
      cases m <;> simp [kids,keys]
    by_cases e:i 0=0
    · simp only [add,if_pos e,keys,List.length_append,List.length_map]
      have := ih (kids m).1 (i ∘ Fin.succ);omega
    · simp only [add,if_neg e,keys,List.length_append,List.length_map]
      have := ih (kids m).2 (i ∘ Fin.succ);omega

end Paper7.NormalBarrier.SparseWalshCI.Trie
#print axioms Paper7.NormalBarrier.SparseWalshCI.Trie.read_add
#print axioms Paper7.NormalBarrier.SparseWalshCI.Trie.key_add

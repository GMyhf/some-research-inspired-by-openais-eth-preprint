import Paper7.NormalBarrierSparseWalshCITrieCost
import Paper7.NormalBarrierSparseWalshCIStorage
import Paper7.NormalBarrierSparseWalshCIMatrix

/-! Count each materialized hash, source read, trie write, constructor
visit and binary-array slot. A costed insertion executes the reported
hash and value worker before it descends through the actual trie. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Work
open QuadraticVerifier Trie Storage Decoding Condenser Finset
open scoped BigOperators

abbrev Job (A : Type*) := A×ℕ

def insert {I : Type*} (hash : I→Job (X n)) (val : I→Job ℤ) (m : Trie.Tree n) : List I→Job (Trie.Tree n)
  | []=>(m,1)
  | i::is=>
    let rest:=insert hash val m is
    let h:=hash i
    let z:=val i
    let a:=countedAdd n rest.1 h.1 z.1
    (a.1,rest.2+h.2+z.2+a.2+1)

theorem insert_returns {I : Type*} (h : I→Job (X n)) (z : I→Job ℤ) (m : Trie.Tree n) (xs : List I) :
    (insert h z m xs).1=insertAll (fun i=>(h i).1) (fun i=>(z i).1) m xs := by
  induction xs with | nil=>rfl | cons i xs ih=>simp [insert,insertAll,add_price,ih]

theorem insert_work {I : Type*} (h : I→Job (X n)) (z : I→Job ℤ) (m : Trie.Tree n) (xs : List I)
    (H V : ℕ) (hc : ∀i,(h i).2≤H) (vc : ∀i,(z i).2≤V) :
    (insert h z m xs).2≤1+xs.length*(H+V+n+2) := by
  induction xs with
  | nil=>simp [insert]
  | cons i xs ih=>
    simp only [insert,add_price,List.length_cons,Nat.add_mul,Nat.one_mul]
    have a:=hc i;have b:=vc i;omega

def marked (f : Option (Fin w)) (m : Trie.Tree w) (i : X w) : Job ℤ :=
  let v:=countedRead w m i
  match f with | none=>v | some j=>(if i j=0 then 0 else v.1,v.2+1)

theorem marked_read (f : Option (Fin w)) (m : Trie.Tree w) :
    (fun i=>(marked f m i).1)=select f (read w m) := by
  funext i;cases f <;> simp [marked,select,testBit,read_price]

theorem marked_cost (f : Option (Fin w)) (m : Trie.Tree w) (i : X w) : (marked f m i).2≤w+2 := by
  cases f <;> simp [marked,read_price]

def compress (h : X w→Job (X b)) (f : Option (Fin w)) (m : Trie.Tree w) : Job (Trie.Tree b) :=
  let a:=insert h (marked f m) .empty (keys m)
  (a.1,a.2+keyWork m)

theorem compress_returns (h : X w→Job (X b)) (f : Option (Fin w)) (m : Trie.Tree w) :
    (compress h f m).1=compressed (fun i=>(h i).1) f m := by
  simp [compress,insert_returns,marked_read,compressed]

theorem compress_work (h : X w→Job (X b)) (f : Option (Fin w)) (m : Trie.Tree w)
    (H : ℕ) (hc : ∀i,(h i).2≤H) :
    (compress h f m).2≤1+(keys m).length*(H+(w+2)+b+2)+nodes m+2*w*(keys m).length := by
  have bound:=insert_work h (marked f m) (.empty) (keys m) H (w+2) hc (marked_cost f m)
  have key:=key_cost m
  change (insert h (marked f m) .empty (keys m)).2+keyWork m≤_;omega

def packed (h : Fin q→X w→Job (X b)) (m : Trie.Tree w) : Store q w (Job (Trie.Tree b)) :=
  fill fun t f=>compress (h t) f m

def total (p : Store q w (Job R)) := ∑t:Fin q,∑f:Option (Fin w),((access p t f).2+1)

def data_ (p : Store q w (Job (Trie.Tree b))) : Decoding.Data (Fin q) (X b) w :=
  fun t f=>read b (access p t f).1

theorem packed_data (h : Fin q→X w→Job (X b)) (m : Trie.Tree w) :
    data_ (packed h m)=observed (fun t i=>(h t i).1) (read w m) := by
  funext t f i;rw [data_,packed,stored,compress_returns];exact compressed_exact ..

theorem packed_work (h : Fin q→X w→Job (X b)) (m : Trie.Tree w) (H : ℕ) (hc : ∀t i,(h t i).2≤H) :
    total (packed h m)≤q*((w+1)*(2+(keys m).length*(H+(w+2)+b+2)+nodes m+2*w*(keys m).length)) := by
  let value:=2+(keys m).length*(H+(w+2)+b+2)+nodes m+2*w*(keys m).length
  calc
    _ ≤ ∑_t:Fin q,∑_f:Option (Fin w),value := by
      apply sum_le_sum;intro t _;apply sum_le_sum;intro f _
      rw [packed,stored];have c:=compress_work (h t) f m H (hc t);dsimp [value];omega
    _ = _ := by simp [value]

end Paper7.NormalBarrier.SparseWalshCI.Work
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.packed_work

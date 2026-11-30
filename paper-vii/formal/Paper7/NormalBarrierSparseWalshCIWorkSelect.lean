import Paper7.NormalBarrierSparseWalshCIWork
import Paper7.NormalBarrierSparseWalshCISortCost
import Paper7.NormalBarrierSparseWalshCIDecoder

/-! Full signed sketch scoring, cached seed minimization and sparse
pruning. The winner, its computed score and the counter are carried
through the same recursion, so each trial is scored just once. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Work
open QuadraticVerifier Trie Storage Decoding Finset
open scoped BigOperators

def sumJobs {I : Type*} (f : I→Job ℤ) : List I→Job ℤ
  | []=>(0,1)
  | i::xs=>let a:=f i;let b:=sumJobs f xs;(a.1+b.1,a.2+b.2+2)

theorem sum_value {I : Type*} (f : I→Job ℤ) (xs : List I) :
    (sumJobs f xs).1=(xs.map (fun i=>(f i).1)).sum := by
  induction xs with | nil=>rfl | cons i xs ih=>simp [sumJobs,ih]

theorem sum_work {I : Type*} (f : I→Job ℤ) (xs : List I) (C : ℕ) (cap : ∀i,(f i).2≤C) :
    (sumJobs f xs).2≤1+xs.length*(C+2) := by
  induction xs with
  | nil=>simp [sumJobs]
  | cons i xs ih=>simp only [sumJobs,List.length_cons,Nat.add_mul,Nat.one_mul];have c:=cap i;omega

def scoreJob (A : Fin q→Option (Fin w)→X b→Job ℤ) : Job ℤ :=
  let row:=fun t=>sumJobs (fun j=>let v:=A t none j;(|v.1|,v.2+1)) (addresses b)
  let x:=sumJobs row (seeds q)
  (x.1,x.2+(b+2)*2^b+q+1)

theorem score_value (A : Fin q→Option (Fin w)→X b→Job ℤ) :
    (scoreJob A).1=scoreRead (fun t f j=>(A t f j).1) := by
  simp only [scoreJob,scoreRead,sum_value]

def scoreCap (q b J : ℕ) := 1+q*(1+2^b*(J+1+2)+2)+(b+2)*2^b+q+1

theorem score_price (A : Fin q→Option (Fin w)→X b→Job ℤ) (J : ℕ) (cap : ∀t f j,(A t f j).2≤J) :
    (scoreJob A).2≤scoreCap q b J := by
  let row:=fun t=>sumJobs (fun j=>let v:=A t none j;(|v.1|,v.2+1)) (addresses b)
  have rc (t : Fin q) : (row t).2≤1+2^b*(J+1+2) := by
    exact sum_work _ _ (J+1) (fun j=>Nat.add_le_add_right (cap t none j) 1) |>.trans_eq (by rw [addresses,List.length_ofFn])
  have bound:=sum_work row (seeds q) _ rc
  rw [seeds,List.length_ofFn] at bound
  change (sumJobs row (seeds q)).2+_+_+1≤_
  unfold scoreCap;change (sumJobs row (List.ofFn (fun i:Fin q=>i))).2+_+_+1≤_;omega

def best {I : Type*} (evaluate : I→Job ℤ) (z : I) : List I→Job (I×ℤ)
  | []=>let a:=evaluate z;((z,a.1),a.2+1)
  | t::xs=>
    let tail_:=best evaluate z xs
    let a:=evaluate t
    (if a.1≤tail_.1.2 then (t,a.1) else tail_.1,tail_.2+a.2+1)

theorem best_returns {I : Type*} (evaluate : I→Job ℤ) (z : I) (xs : List I) :
    (best evaluate z xs).1=(minimum (fun i=>(evaluate i).1) z xs,(evaluate (minimum (fun i=>(evaluate i).1) z xs)).1) := by
  induction xs with
  | nil=>rfl
  | cons t xs ih=>simp only [best,ih,minimum];split <;> rfl

theorem best_price {I : Type*} (evaluate : I→Job ℤ) (z : I) (xs : List I) (C : ℕ) (cap : ∀i,(evaluate i).2≤C) :
    (best evaluate z xs).2≤(xs.length+1)*(C+1) := by
  induction xs with
  | nil=>simp [best];exact cap z
  | cons t xs ih=>simp only [best,List.length_cons,Nat.add_mul,Nat.one_mul] at *;have a:=cap t;omega

theorem keys_cube (m : Trie.Tree w) : (keys m).length≤2^w := by
  rw [←List.toFinset_card_of_nodup (nodup m)]
  exact (card_le_univ _).trans_eq (card_cube _)

def pruneJob (m : Trie.Tree w) (k : ℕ) : Job (Trie.Tree w) :=
  let sorted:=SortCost.sort (fun i j=>decide ((read w m j).natAbs≤(read w m i).natAbs)) w (keys m)
  let mask:=sorted.1.take k
  let out_:=insert (fun i=>(i,1)) (countedRead w m) .empty mask
  (out_.1,out_.2+sorted.2*(2*(w+1)+4)+keyWork m+mask.length+1)

theorem prune_returns (m : Trie.Tree w) (k : ℕ) : (pruneJob m k).1=prune m k := by
  let cmp:=fun i j=>decide ((read w m j).natAbs≤(read w m i).natAbs)
  have eq:=(SortCost.sort_exact cmp w (keys m) (keys_cube m)).1
  simp only [pruneJob,insert_returns,read_price,prune,Largest.sorted]
  exact congrArg (fun list_=>insertAll id (read w m) .empty (list_.take k)) eq

def pruneCap (w size allocated : ℕ) :=
  1+size*(1+(w+1)+w+2)+((6*w+1)*size+1)*(2*(w+1)+4)+allocated+2*w*size+size+1

theorem prune_price (m : Trie.Tree w) (k : ℕ) : (pruneJob m k).2≤pruneCap w (keys m).length (nodes m) := by
  let cmp:=fun i j=>decide ((read w m j).natAbs≤(read w m i).natAbs)
  let s:=SortCost.sort cmp w (keys m)
  obtain ⟨eq,sc⟩:=SortCost.sort_exact cmp w (keys m) (keys_cube m)
  let mask:=s.1.take k
  have len:mask.length≤(keys m).length := by
    rw [List.length_take];exact (min_le_right ..).trans_eq ((congrArg List.length eq).trans (List.mergeSort_perm _ cmp).length_eq)
  have ci:=insert_work (fun i:X w=>(i,1)) (countedRead w m) .empty mask 1 (w+1)
    (fun _=>le_rfl) (fun i=>by rw [read_price])
  have cm:=Nat.mul_le_mul_right (1+(w+1)+w+2) len
  have sm:=Nat.mul_le_mul_right (2*(w+1)+4) sc
  have kw:=key_cost m
  change (insert (fun i=>(i,1)) (countedRead w m) .empty mask).2+s.2*(2*(w+1)+4)+keyWork m+mask.length+1≤_
  unfold pruneCap;change s.2*(2*(w+1)+4)≤_ at sm;omega

end Paper7.NormalBarrier.SparseWalshCI.Work
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.score_price
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.prune_price

import Paper7.NormalBarrierSparseWalshCILargest

/-! Counted bottom-up depth budget for stable mergesort. The returned
list is definitionally characterized by the same stable merge and
contiguous half-split as List.mergeSort. The counter charges comparisons
and the linear work for splitting and joining lists. -/
namespace Paper7.NormalBarrier.SparseWalshCI.SortCost
open List

def merge (le_ : I→I→Bool) : List I→List I→List I×ℕ
  | [],ys=>(ys,1)
  | x::xs,[]=>(x::xs,1)
  | x::xs,y::ys=>if le_ x y then
      let r:=merge le_ xs (y::ys);(x::r.1,r.2+1)
    else let r:=merge le_ (x::xs) ys;(y::r.1,r.2+1)

theorem merge_exact (le_ : I→I→Bool) (xs ys : List I) :
    (merge le_ xs ys).1=List.merge xs ys le_ ∧ (merge le_ xs ys).2≤xs.length+ys.length+1 := by
  induction xs,ys using merge.induct le_ with
  | case1 ys=>simp [merge]
  | case2 x xs=>simp [merge]
  | case3 x xs y ys e ih=>
    have bound:=ih.2;simp only [List.length_cons] at bound
    simp [merge,e,ih.1];omega
  | case4 x xs y ys e ih=>
    have bound:=ih.2;simp only [List.length_cons] at bound
    simp [merge,e,ih.1];omega

def sort (le_ : I→I→Bool) : ℕ→List I→List I×ℕ
  | 0,xs=>(xs,1)
  | _+1,[]=>([],1)
  | _+1,[x]=>([x],1)
  | n+1,x::y::xs=>
    let l:=x::y::xs
    let halves:=MergeSort.Internal.splitInTwo (⟨l,rfl⟩:{p:List I//p.length=l.length})
    let left:=sort le_ n halves.1.1
    let right:=sort le_ n halves.2.1
    let joint:=merge le_ left.1 right.1
    (joint.1,left.2+right.2+joint.2+2*l.length+1)

theorem sort_exact (le_ : I→I→Bool) (n : ℕ) (xs : List I) (cap : xs.length≤2^n) :
    (sort le_ n xs).1=xs.mergeSort le_ ∧ (sort le_ n xs).2≤(6*n+1)*xs.length+1 := by
  induction n generalizing xs with
  | zero=>
    cases xs with
    | nil=>simp [sort]
    | cons x xs=>cases xs with
      | nil=>simp [sort]
      | cons y ys=>simp at cap
  | succ n ih=>
    cases xs with
    | nil=>simp [sort]
    | cons x xs=>cases xs with
      | nil=>simp [sort]
      | cons y ys=>
        let whole:=x::y::ys
        let v:=MergeSort.Internal.splitInTwo (⟨whole,rfl⟩:{p:List I//p.length=whole.length})
        have a:=v.1.2
        have b:=v.2.2
        have pow_ : whole.length≤2^n*2:=by simpa only [pow_succ] using cap
        obtain ⟨leq,lc⟩:=ih v.1.1 (by omega)
        obtain ⟨req,rc⟩:=ih v.2.1 (by omega)
        obtain ⟨meq,mc⟩:=merge_exact le_ (sort le_ n v.1.1).1 (sort le_ n v.2.1).1
        have al:=List.mergeSort_perm v.1.1 le_
        have bl:=List.mergeSort_perm v.2.1 le_
        conv at mc => rhs;rw [leq,req,al.length_eq,bl.length_eq]
        have len : v.1.1.length+v.2.1.length=whole.length:=by omega
        have two : 2≤whole.length:=by simp [whole]
        constructor
        · rw [sort,List.mergeSort]
          exact meq.trans (by rw [leq,req])
        · change (sort le_ n v.1.1).2+(sort le_ n v.2.1).2+
            (merge le_ (sort le_ n v.1.1).1 (sort le_ n v.2.1).1).2+2*whole.length+1≤
              (6*(n+1)+1)*whole.length+1
          have m:=congrArg (fun z=>(6*n+1)*z) len
          nlinarith only [lc,rc,mc,m,two,len]

end Paper7.NormalBarrier.SparseWalshCI.SortCost
#print axioms Paper7.NormalBarrier.SparseWalshCI.SortCost.sort_exact

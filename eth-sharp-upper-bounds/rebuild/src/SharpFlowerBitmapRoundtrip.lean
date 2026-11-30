import SharpFlowerReverseRaw
import SharpFlowerBitmapAll

namespace ETHSharpOuter.SparseDfs.Flower

/-- All width-k clauses are reached by some source radix lane. Padding
uses only the last digit and adds no literal. -/
theorem rank_covers {n k : ℕ} (C : Finset (Fin n)) (width : C.card≤k) :
    ∃ j<(n+1)^k, heart k ⟨j,n⟩=C := by
  let L:=C.toList
  let word (i : Fin k) : Fin (n+1) :=
    if h:i.val<L.length then L[i.val].castSucc else Fin.last n
  let r : Fin ((n+1)^k) := finFunctionFinEquiv word
  refine ⟨r.val,r.isLt,?_⟩
  rw [equivalent_heart k ⟨r.val,n⟩ r.isLt]
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change (∃ j : Fin k, finFunctionFinEquiv.symm r j=i.castSucc) ↔ i∈C
  rw [show r=finFunctionFinEquiv word from rfl,Equiv.symm_apply_apply]
  constructor
  · rintro ⟨j,eq⟩
    unfold word at eq
    by_cases h : j.val<L.length
    · rw [dif_pos h] at eq
      have pred : L[j.val]=i := Fin.ext (congrArg (fun z : Fin (n+1)=>z.val) eq)
      exact Finset.mem_toList.mp (pred ▸ List.getElem_mem h)
    · rw [dif_neg h] at eq
      have wt := congrArg Fin.val eq
      change n=i.val at wt
      exact (Nat.ne_of_lt i.isLt wt.symm).elim
  · intro m
    obtain ⟨j,h,e⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr m)
    have fit : j<k := h.trans_le ((Finset.length_toList C).le.trans width)
    refine ⟨⟨j,fit⟩,?_⟩
    have hh : j<L.length := h
    simp only [word,dif_pos hh]
    exact congrArg Fin.castSucc e

namespace AnyBitmap
variable {k : ℕ}
theorem len (x : AnyBitmap k) : x.vector.length=x.cap := by simp [vector]
def reverseRaw (x : AnyBitmap k) : ReverseBitmap k := ⟨x.slots,x.vector,x.len⟩

theorem reverse_image (x : AnyBitmap k) (wide : ∀ C∈x.rows, (C : Finset (Fin x.slots)).card≤k)
    (C : Finset (Fin x.slots)) :
    C∈x.reverseRaw.acc x.vector.length ↔ C∈x.rows := by
  change C∈x.reverseRaw.acc x.reverseRaw.bitmap.length ↔ C∈x.rows
  rw [x.reverseRaw.collected _ le_rfl]
  constructor
  · rintro ⟨i,hi,_,lane,eq⟩
    change x.vector[i]=true at lane
    simp only [vector,List.getElem_map] at lane
    rw [List.getElem_range] at lane
    exact eq ▸ of_decide_eq_true lane
  · intro in_
    obtain ⟨i,hi,eq⟩ := rank_covers C (wide C in_)
    have bound : i<x.vector.length := by rw [x.len];exact hi
    refine ⟨i,bound,bound,?_,eq⟩
    change x.vector[i]=true
    simp only [vector,List.getElem_map]
    rw [List.getElem_range,eq,decide_eq_true_eq]
    exact in_
end AnyBitmap

#print axioms AnyBitmap.reverse_image
end ETHSharpOuter.SparseDfs.Flower



import Paper7.NormalBarrierSparseWalshCITapeTypedSort

/-! A binary sort key places the bin ordinal in its least significant
field, the complement of the magnitude above it and the seed above
both. This fixes the original stable tie order exactly. -/
namespace Paper7.NormalBarrier.SparseWalshCI.RankNumbers
open NativeBinary NativeDfsControl.Files

theorem low_join (u v x y:ℕ) (fits:x<2^u):
    BitStream.low (u+v) (2^u*y+x) []=BitStream.low u x []++BitStream.low v y [] := by
  rw [NativeBinaryGeometrySplit.low_split,Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt fits,Nat.add_zero]
  rw [←NativeBinary.low_mod u (2^u*y+x),Nat.mul_add_mod,Nat.mod_eq_of_lt fits]
theorem combined (u v x y:ℕ) (hx:x<2^u) (hy:y<2^v):2^u*y+x<2^(u+v) := by
  rw [pow_add];have lim:=Nat.mul_le_mul_left (2^u) hy;rw [Nat.mul_succ] at lim;omega
theorem block_lt {n a b i j:ℕ} (h:a<b) (inside:i<n):a*n+i<b*n+j := by
  have bound:=Nat.mul_le_mul_right n h;rw [Nat.succ_mul] at bound;omega
theorem block_le {n a b i j:ℕ} (il:i<n) (jl:j<n):
    a*n+i≤b*n+j↔a<b ∨ (a=b ∧ i≤j) := by
  by_cases l:a<b
  · exact ⟨fun _=>Or.inl l,fun _=>(block_lt l il).le⟩
  by_cases g:b<a
  · have z:b*n+j<a*n+i:=block_lt g jl;omega
  · have eq_:a=b:=by omega
    simp [eq_]

def rankVal (cap base weight i:ℕ):=(cap-weight)*base+i
theorem numerical {n k a b i j:ℕ} (ha:a≤k) (hb:b≤k) (il:i<n) (jl:j<n):
    rankVal k n a i≤rankVal k n b j↔b<a ∨ (b=a ∧ i≤j) := by rw [rankVal,rankVal,block_le il jl];omega

theorem original_order {n:ℕ} (w:Fin n→ℕ) (cap base:ℕ) (values:∀i,w i≤cap) (room:n≤base):
    (Largest.sorted w (List.finRange n)).Pairwise (fun i j=>rankVal cap base (w i) i.val≤rankVal cap base (w j) j.val) := by
  let cmp:=fun i j:Fin n=>decide (w j≤w i)
  let xs:=List.finRange n
  let ranked:=xs.zipIdx.mergeSort (List.zipIdxLE cmp)
  have trans_:∀a b c,cmp a b→cmp b c→cmp a c:=by intro a b c ab bc;exact decide_eq_true (le_trans (of_decide_eq_true bc) (of_decide_eq_true ab))
  have total:∀a b,cmp a b||cmp b a:=by intro a b;by_cases h:w a≤w b <;>simp [cmp,h,le_of_not_ge]
  have ordered:=List.sorted_mergeSort (List.zipIdxLE_trans trans_) (List.zipIdxLE_total total) xs.zipIdx
  have idx (a:Fin n×ℕ) (h:a∈ranked):a.1.val=a.2:=by
    obtain ⟨i,j⟩:=a;have mem:(i,j)∈xs.zipIdx:=List.mem_mergeSort.mp h
    obtain ⟨at_,eq_⟩:=List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp mem)
    change (List.finRange n)[j]=i at eq_;simpa only [List.getElem_finRange] using (congrArg Fin.val eq_).symm
  change (xs.mergeSort cmp).Pairwise _
  rw [←List.mergeSort_zipIdx,List.pairwise_map]
  apply List.pairwise_of_forall_sublist
  intro a b sub
  have ra:=idx a (sub.subset (by simp));have rb:=idx b (sub.subset (by simp))
  have order:(List.zipIdxLE cmp a b)=true:=ordered.forall_sublist sub
  rw [numerical (values a.1) (values b.1) (a.1.isLt.trans_le room) (b.1.isLt.trans_le room)]
  by_cases g:w b.1<w a.1
  · exact Or.inl g
  · have le_:w b.1≤w a.1:=by by_contra no;simp [List.zipIdxLE,cmp,no] at order
    have eq_:w b.1=w a.1:=by omega
    have tie:a.2≤b.2:=by simpa [List.zipIdxLE,cmp,eq_] using order
    exact Or.inr ⟨eq_,ra ▸ rb ▸ tie⟩

end Paper7.NormalBarrier.SparseWalshCI.RankNumbers
#print axioms Paper7.NormalBarrier.SparseWalshCI.RankNumbers.original_order


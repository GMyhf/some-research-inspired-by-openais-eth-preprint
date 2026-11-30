import Paper7.DNNFOriginalPublicBytePrograms

/-! Both byte-packing passes use disjoint actual operand and write
addresses. The backup remains readable while all eight track bits are
written below it, including the two unary header sections. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.Packed
open SourceTape SourceTape.BagSource WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter

theorem saved_bit (L n : ℕ) (fit:L≤n) (m : ℤ→Bool) (i : ℕ) (hi:i<L):
    rows 0 m (saveRows L n) (8*n+i:ℕ)=m i:=by
  have member (j : ℕ) (hj:j<L):urow j (8*n+j) id∈saveRows L n:=List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  have fields (r : Row) (live:r∈saveRows L n):∃j,j<L ∧ r=urow j (8*n+j) id:=by
    obtain ⟨j,h,rfl⟩:=List.mem_map.mp live
    exact ⟨j,List.mem_range.mp h,rfl⟩
  have run_:=Flat.separated_rows (saveRows L n) m (by
    intro r hr s hs
    obtain ⟨j,h,rfl⟩:=fields r hr
    obtain ⟨k,_,rfl⟩:=fields s hs
    change j≠8*n+k ∧ j≠8*n+k;omega) (by
    intro r hr s hs eq
    obtain ⟨j,_,rfl⟩:=fields r hr
    obtain ⟨k,_,rfl⟩:=fields s hs
    change 8*n+j=8*n+k at eq
    rw [Nat.add_left_cancel eq]) _ (member i hi)
  exact run_.trans (read_u _ _ _ _)

theorem byte_member (n a w i : ℕ) (h : Fin 8) (hi:i<n):rowAt n a w i h∈byteRows n a w:=by
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨h,List.mem_finRange h,rfl⟩⟩

theorem byte_shape {r : Row} (mem:r∈byteRows n a w):∃i,i<n ∧ ∃h : Fin 8,r=rowAt n a w i h:=by
  obtain ⟨i,hin,hm⟩:=List.mem_flatMap.mp mem
  obtain ⟨h,_,rfl⟩:=List.mem_map.mp hm
  exact ⟨i,List.mem_range.mp hin,h,rfl⟩

theorem byte_at (n a w i : ℕ) (h : Fin 8) (hi:i<n) (m : ℤ→Bool):
    rows 0 m (byteRows n a w) (8*i+h.val:ℕ)=glyph (mode a w i) h (m (8*n+(i-(a+w)):ℕ)):=by
  have ran:=Flat.separated_rows (byteRows n a w) m (by
    intro r hr s hs
    obtain ⟨j,_,p,rfl⟩:=byte_shape hr
    obtain ⟨k,km,q,rfl⟩:=byte_shape hs
    change 8*n+(j-(a+w))≠8*k+q.val ∧ 8*n+(j-(a+w))≠8*k+q.val
    have bound:=q.isLt;omega) (by
    intro r hr s hs eq
    obtain ⟨j,_,p,rfl⟩:=byte_shape hr
    obtain ⟨k,_,q,rfl⟩:=byte_shape hs
    change 8*j+p.val=8*k+q.val at eq
    have pfit:=p.isLt;have qfit:=q.isLt
    have same:j=k:=by omega
    have pos:p=q:=Fin.ext (by omega)
    rw [same,pos]) _ (byte_member n a w i h hi)
  exact ran.trans (read_u _ _ _ _)

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.Packed
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.Packed.byte_at

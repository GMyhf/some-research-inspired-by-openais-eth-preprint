import Paper7.DNNFOriginalPublicByteBanks

/-! Every expanded byte is the actual original tape symbol, for every
permitted payload and both possibly empty header segments. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.Packed
open SourceTape SourceTape.BagSource WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree

theorem length_file (a w : ℕ) (xs : List Bool):(Raw.file a w xs).length=a+w+xs.length:=by
  simp only [Raw.file,List.length_append,List.length_replicate,List.length_map]

theorem file_symbol (a w i : ℕ) (xs : List Bool) (hi:i<a+w+xs.length):
    (Raw.file a w xs)[i]?=some (mode a w i (SourceTape.input xs (i-(a+w):ℕ))):=by
  by_cases lo:i<a
  · simp [Raw.file,List.getElem?_append,mode,lo]
  · by_cases mid:i<a+w
    · simp [Raw.file,List.getElem?_append,mode,lo,mid,show i-a<w from by omega]
    · have fit:i-(a+w)<xs.length:=by omega
      have found:=Flat.external_at xs.get (⟨i-(a+w),fit⟩:Fin xs.length)
      simp only [Raw.file,List.getElem?_append,List.length_append,List.length_replicate,if_neg mid,List.getElem?_map,
        List.getElem?_eq_getElem fit,Option.map_some,mode,if_neg lo,SourceTape.input,found,List.get_eq_getElem]

def repack (L a w : Term d):Family d:=
  let n:=(a.plus w).plus L
  .seq (saved L n) (expand n a w)

theorem actual_prefix (L a w : Term d) (v : Fin d→ℕ) (xs : List Bool) (len:L.eval v=xs.length):
    let file:=Raw.file (a.eval v) (w.eval v) xs
    agree (8*file.length) (rows 0 (SourceTape.input xs) ((repack L a w).rows v)) (NativeBinary.memory (bytes file)):=by
  let A:=a.eval v
  let W:=w.eval v
  let n:=A+W+xs.length
  let file:=Raw.file A W xs
  let M:=rows 0 (SourceTape.input xs) (saveRows xs.length n)
  have shape:file.length=n:=length_file .. 
  have programs:(repack L a w).rows v=saveRows xs.length n++byteRows n A W:=by
    simp only [repack,Family.rows,saved_rows,expand_rows,Term.plus,Term.eval,Bin.eval,len];rfl
  change agree (8*file.length) _ _
  intro j small
  change j<8*file.length at small
  change rows _ _ ((repack L a w).rows v) _=NativeBinary.memory (bytes file) _
  rw [programs,Flat.rows_append]
  let i:=j/8
  let h:Fin 8:=⟨j%8,Nat.mod_lt _ (by decide)⟩
  have ix:i<n:=by change j/8<n;rw [shape] at small;omega
  have pos:j=8*i+h.val:=(Nat.div_add_mod j 8).symm
  rw [pos]
  change rows 0 M (byteRows n A W) (8*i+h.val:ℕ)=_
  rw [byte_at n A W i h ix M,actual_byte file i h (ix.trans_eq shape.symm),file_symbol A W i xs ix]
  unfold glyph
  by_cases low:i<A
  · simp only [mode,if_pos low]
  · by_cases slot:i<A+W
    · simp only [mode,if_neg low,if_pos slot]
    · have fit:i-(A+W)<xs.length:=by dsimp only [n] at ix;omega
      have loaded:=saved_bit xs.length n (by dsimp only [n];omega) (SourceTape.input xs) (i-(A+W)) fit
      rw [show M (8*n+(i-(A+W)):ℕ)=SourceTape.input xs (i-(A+W):ℕ) from loaded]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.Packed
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.Packed.actual_prefix

import Paper7.AlgebraPermissionCoordinateSweep

/-! The same sequential accumulator runs through real nested range
loops. Each output index is the exact cumulative number of triple
products already processed. -/
namespace Paper7.PermissionCoordinateBlocks
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionCoordinateAccumulate PermissionCoordinateSweep

theorem blocks_length {I:Type} (f:ℕ→List I) (n q:ℕ) (lengths:∀i,(f i).length=q):
    ((List.range n).flatMap f).length=n*q:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,ih,lengths,Nat.succ_mul]

theorem repeated {I:Type} (w:ℕ) (addr:I→Three ℕ) (d:ℕ) (f:ℕ→I) (n:ℕ):
    sweep w addr d ((List.range n).map f)=(List.range n).flatMap (fun j=>block w addr (spot w d j) (f j)):=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [List.range_succ,List.map_append,List.flatMap_append,join,ih]
    simp only [List.map_cons,List.map_nil,List.flatMap_singleton,List.length_map,List.length_range,sweep,List.append_nil]

theorem blocks {I:Type} (w:ℕ) (addr:I→Three ℕ) (d:ℕ) (f:ℕ→List I) (n q:ℕ) (lengths:∀i,(f i).length=q):
    sweep w addr d ((List.range n).flatMap f)=(List.range n).flatMap (fun j=>sweep w addr (spot w d (j*q)) (f j)):=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [List.range_succ,List.flatMap_append,List.flatMap_append,List.flatMap_singleton,List.flatMap_singleton,join,ih,
      blocks_length _ _ _ lengths]

def program {I:Type} (w bank:ℕ) (addr:I→Three ℕ) (l:List I):List Row:=zeroRows w bank++sweep w addr bank l

theorem evaluate {I:Type} (w bank:ℕ) (m:ℤ→Bool) (addr:I→Three ℕ) (values:I→Three (Word w)) (l:List I)
    (valid:∀i∈l,ready m bank addr values i):
    let end_:=rows 0 m (program w bank addr l)
    (∀j:ℕ,j<bank → end_ j=m j) ∧ view end_ (spot w bank l.length) w=encode w ((l.map (term values)).sum):=by
  let init:=rows 0 m (zeroRows w bank)
  have prior:∀j:ℕ,j<bank → init j=m j:=map_old w _ _ bank _ m
  have initial:view init bank w=encode w (0:Word w):=by
    dsimp only [init];rw [zero_value,show (0:Word w)=(0:ℕ) by simp,encode_cast]
  have input:∀i∈l,ready init bank addr values i:=by
    intro i hi;obtain ⟨a,b,c,x,y,z⟩:=valid i hi
    exact ⟨a,b,c,(below_view m init bank _ w prior a).trans x,(below_view m init bank _ w prior b).trans y,
      (below_view m init bank _ w prior c).trans z⟩
  obtain ⟨kept,val⟩:=execute w bank addr values l bank init 0 le_rfl input initial
  dsimp only;simp only [program,rows_append]
  exact ⟨fun j hj=>(kept j hj).trans (prior j hj),by simpa only [zero_add] using val⟩

#print axioms blocks
#print axioms evaluate
end Paper7.PermissionCoordinateBlocks

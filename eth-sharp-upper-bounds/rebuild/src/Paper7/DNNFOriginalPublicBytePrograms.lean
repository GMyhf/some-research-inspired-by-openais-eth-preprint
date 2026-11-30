import Paper7.DNNFOriginalPublicRawPlanes
import Paper7.WordMultiTapeSeparatedRows

/-! Public counter templates first copy the original payload past the
entire output window, then expand every tagged original symbol to the
eight actual tracks consumed by both original reader machines. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.Packed
open SourceTape SourceTape.BagSource WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter

def urow (x y : ℕ) (f : Bool→Bool) : Row:=⟨x,x,y,Flat.mask (fun b _=>f b)⟩
def ugate (x y : Term k) (f : Bool→Bool) : Family k:=.gate x x y (Flat.mask (fun b _=>f b))
theorem read_u (x y : ℕ) (f : Bool→Bool) (m : ℤ→Bool):Flat.readRow (urow x y f) m=f (m x):=Flat.mask_value (fun b _=>f b) (m x) (m x)

def saved (L n : Term d):Family d:=
  let i:=Term.var (Fin.last d)
  .each L (ugate i (((Term.constant 8).times n.up).plus i) id)
def saveRows (L n : ℕ):=(List.range L).map (fun i=>urow i (8*n+i) id)

theorem saved_rows (L n : Term d) (v : Fin d→ℕ):(saved L n).rows v=saveRows (L.eval v) (n.eval v):=by
  simp only [saved,Family.rows,ugate,Term.plus,Term.eval,Term.times_value,Term.lifted,extend,Fin.lastCases_last,Bin.eval]
  unfold saveRows
  induction List.range (L.eval v) with
  | nil=>rfl
  | cons j ls ih=>simp only [List.flatMap_cons,List.singleton_append,List.map_cons,ih];rfl

def mode (a w i : ℕ) : Bool→Raw.Input:=
  if i<a then fun _=>.digit else if i<a+w then fun _=>.slot else Raw.Input.bit
def glyph (f : Bool→Raw.Input) (h : Fin 8) (b : Bool):=Raw.alphabet.put (some (f b)) h
def block (hs : List (Fin 8)) (f : Bool→Raw.Input) (src dst : Term k) : Family k:=
  hs.foldr (fun h body=>.seq (ugate src (dst.plus (.constant h.val)) (glyph f h)) body) .empty

theorem block_rows (hs : List (Fin 8)) (f : Bool→Raw.Input) (src dst : Term k) (v : Fin k→ℕ):
    (block hs f src dst).rows v=hs.map (fun h=>urow (src.eval v) (dst.eval v+h.val) (glyph f h)):=by
  induction hs with
  | nil=>rfl
  | cons h hs ih=>change _::(block hs f src dst).rows v=_;rw [ih];rfl

def body (n a w i : Term d) : Family d:=
  let zero:=Term.constant 0
  let off:=a.plus w
  let tmp:=((Term.constant 8).times n).plus (i.minus off)
  let pos:=(Term.constant 8).times i
  let load:=fun (f : Bool→Raw.Input)=>block (List.finRange 8) f tmp pos
  let low:=i.plus (.constant 1)
  .branch (low.minus a) zero (load (fun _=>.digit))
    (.branch (low.minus off) zero (load (fun _=>.slot)) (load Raw.Input.bit))

def rowAt (n a w i : ℕ) (h : Fin 8):=urow (8*n+(i-(a+w))) (8*i+h.val) (glyph (mode a w i) h)
def byteRows (n a w : ℕ):=(List.range n).flatMap (fun i=>(List.finRange 8).map (rowAt n a w i))
def expand (n a w : Term d) : Family d:=.each n (body n.up a.up w.up (.var (Fin.last d)))

theorem body_rows (n a w i : Term d) (v : Fin d→ℕ):
    (body n a w i).rows v=(List.finRange 8).map (rowAt (n.eval v) (a.eval v) (w.eval v) (i.eval v)):=by
  simp only [body,Family.rows,Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value,block_rows]
  rw [show rowAt (n.eval v) (a.eval v) (w.eval v) (i.eval v)=(fun h=>urow (8*n.eval v+(i.eval v-(a.eval v+w.eval v))) (8*i.eval v+h.val) (glyph (mode (a.eval v) (w.eval v) (i.eval v)) h)) from rfl]
  by_cases l:i.eval v<a.eval v
  · simp only [show i.eval v+1-a.eval v=0 from by omega,if_true,mode,if_pos l]
  · have miss:i.eval v+1-a.eval v≠0:=by omega
    by_cases r:i.eval v<a.eval v+w.eval v
    · simp only [if_neg miss,show i.eval v+1-(a.eval v+w.eval v)=0 from by omega,if_true,mode,if_neg l,if_pos r]
    · have miss2:i.eval v+1-(a.eval v+w.eval v)≠0:=by omega
      simp only [if_neg miss,if_neg miss2,mode,if_neg l,if_neg r]

theorem expand_rows (n a w : Term d) (v : Fin d→ℕ):
    (expand n a w).rows v=byteRows (n.eval v) (a.eval v) (w.eval v):=by
  simp only [expand,Family.rows,body_rows,Term.lifted,Term.eval,extend,Fin.lastCases_last,byteRows]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.Packed
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.Packed.expand_rows

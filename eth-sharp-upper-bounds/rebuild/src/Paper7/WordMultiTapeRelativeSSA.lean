import Paper7.WordMultiTapeFlatAIG

/-! Every mutable update expands into one whole immutable Boolean
layer. Relative references point only to the preceding layer and
never need a run-time latest-write oracle. -/
namespace Paper7.WordSimulation.MultiTape.RelativeSSA
open Interpreter

structure Gate where
  x : ℕ
  y : ℕ
  lut : Fin 16

def peek (s : List Bool) (i : ℕ):=s[i]?.getD false
def appendGate (s : List Bool) (g : Gate):=truth g.lut (peek s g.x) (peek s g.y)::s
def eval (gs : List Gate) (s : List Bool):=gs.foldl appendGate s
def gap (W j x : ℕ):=j+(W-1-x)
def cell (W : ℕ) (r : Row) (j : ℕ) : Gate:=
  if j=r.dst then ⟨gap W j r.first,gap W j r.second,r.lut⟩
  else ⟨gap W j j,gap W j j,Flat.mask (fun a _=>a)⟩
def batch (W : ℕ) (r : Row):=(List.range W).map (cell W r)
def layers (W : ℕ) (rs : List Row):=rs.flatMap (batch W)
def segment (W : ℕ) (m : ℤ→Bool):=((List.range W).map (fun i : ℕ=>m (i:ℤ))).reverse

theorem segment_length (W : ℕ) (m : ℤ→Bool) : (segment W m).length=W:=by simp [segment]

theorem segment_at (W i : ℕ) (hi : i<W) (m : ℤ→Bool) (tail : List Bool) :
    peek (segment W m++tail) (W-1-i)=m i:=by
  have h : W-1-i<(segment W m).length:=by rw [segment_length];omega
  rw [peek,List.getElem?_append_left h,List.getElem?_eq_getElem h,Option.getD_some]
  simp only [segment,List.getElem_reverse,List.length_map,List.length_range,List.getElem_map,List.getElem_range]
  congr 1;omega

theorem with_prefix (W i j : ℕ) (hi : i<W) (front : List Bool) (len : front.length=j)
    (m : ℤ→Bool) (tail : List Bool) : peek (front++(segment W m++tail)) (gap W j i)=m i:=by
  have h : front.length≤gap W j i:=by simp [gap,len]
  rw [peek,List.getElem?_append_right h,show gap W j i-front.length=W-1-i from by simp [gap,len]]
  exact segment_at W i hi m tail

theorem batch_eval (W : ℕ) (r : Row) (m : ℤ→Bool) (tail : List Bool)
    (hx : r.first<W) (hy : r.second<W) :
    eval (batch W r) (segment W m++tail)=segment W (writeRow 0 m r)++(segment W m++tail):=by
  let next:=writeRow 0 m r
  have all_ (j : ℕ) (hj : j≤W) :
      eval ((List.range j).map (cell W r)) (segment W m++tail)=segment j next++(segment W m++tail):=by
    induction j with
    | zero=>rfl
    | succ j ih=>
      have prev:=ih (by omega)
      have p : j<W:=by omega
      simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,eval,List.foldl_append,List.foldl_cons,List.foldl_nil] at prev ⊢
      rw [prev]
      have get (i : ℕ) (h : i<W) := with_prefix W i j h (segment j next) (segment_length ..) m tail
      have bit : truth (cell W r j).lut (peek (segment j next++(segment W m++tail)) (cell W r j).x)
          (peek (segment j next++(segment W m++tail)) (cell W r j).y)=next j:=by
        by_cases same : j=r.dst
        · have gate : cell W r j=⟨gap W j r.first,gap W j r.second,r.lut⟩:=if_pos same
          rw [gate]
          change truth r.lut (peek _ (gap W j r.first)) (peek _ (gap W j r.second))=_
          rw [get _ hx,get _ hy,same]
          simp [next,writeRow]
        · have gate : cell W r j=⟨gap W j j,gap W j j,Flat.mask (fun a _=>a)⟩:=if_neg same
          rw [gate]
          change truth (Flat.mask (fun a _=>a)) (peek _ (gap W j j)) (peek _ (gap W j j))=_
          rw [get _ p,Flat.mask_value]
          have dis : (j:ℤ)≠(r.dst:ℤ):=by exact_mod_cast same
          simp [next,writeRow,dis]
      change (_::_)=segment (j+1) next++(segment W m++tail)
      rw [bit]
      simp [segment,List.range_succ]
  exact all_ W le_rfl

theorem size (W : ℕ) (rs : List Row) : (layers W rs).length=W*rs.length:=by
  induction rs with
  | nil=>simp [layers]
  | cons r rs ih=>change (batch W r++layers W rs).length=_;simp [batch,ih,Nat.mul_succ,Nat.add_comm]

end Paper7.WordSimulation.MultiTape.RelativeSSA
#print axioms Paper7.WordSimulation.MultiTape.RelativeSSA.batch_eval

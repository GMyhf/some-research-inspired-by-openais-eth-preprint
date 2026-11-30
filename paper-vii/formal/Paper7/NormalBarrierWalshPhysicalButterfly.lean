import Paper7.NormalBarrierWalshPhysicalPacked

/-! The two physical passes agree on the actual bytes at their boundary.
The final tape holds full sum, full difference, full sum, full difference,
in coefficient order, with a true start flag at every coefficient. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Interleave
open NativeBinary FinitePrecision WordSimulation.MultiTape WordSimulation.MultiTape.Streaming

def data_ (m:Mode) (cs:List Column):List Pair:=(bytes m cs).map (fun z=>(sumTrack z,diffTrack z))
def item (w:ℕ) (x y:Word (w+1)) (m:Mode):Piece:=
  let c:Column:=⟨true,decide (x.val%2=1),decide (y.val%2=1)⟩
  ⟨((add m c).1,(sub m c).1),data_ (advance_ m c) (word w (x.val/2) (y.val/2) false)⟩
theorem content_item (w:ℕ) (x y:Word (w+1)) (m:Mode):
    (item w x y m).content=data_ m (word (w+1) x.val y.val true):=rfl

theorem marked (w x y:ℕ) (first:Bool) (m:Mode):block first (data_ m (word w x y first))=bytes m (word w x y first):=by
  induction w generalizing x y m first with
  | zero=>rfl
  | succ w ih=>
    let c:Column:=⟨first,decide (x%2=1),decide (y%2=1)⟩
    change emit m c::block false (data_ (advance_ m c) (word w (x/2) (y/2) false))=emit m c::bytes (advance_ m c) (word w (x/2) (y/2) false)
    rw [ih]

def tag : Bool→List Bool→List Digit
  | _,[]=>[]
  | s,x::xs=>some (s,x)::tag false xs
theorem stream_eq (b s:Bool) (xs:List Pair):stream b s xs=tag s (xs.map (bit b)):=by
  induction xs generalizing s with
  | nil=>rfl
  | cons a xs ih=>simp only [stream,List.map_cons,tag,ih]
theorem item_result (w:ℕ) (x y:Word (w+1)) (m:Mode):
    both (item w x y m)=tag true (encode _ (x+y))++tag true (encode _ (x-y)):=by
  rw [both,content_item,stream_eq,stream_eq]
  have sums_: (data_ m (word (w+1) x.val y.val true)).map (bit false)=encode (w+1) (x+y):=by
    simp only [data_,List.map_map,Function.comp_def,bit];exact (two_words (w+1) x y m).1
  have diffs_: (data_ m (word (w+1) x.val y.val true)).map (bit true)=encode (w+1) (x-y):=by
    simp only [data_,List.map_map,Function.comp_def,bit,if_true];exact (two_words (w+1) x y m).2
  rw [sums_,diffs_]

def items (w:ℕ):Mode→List (Word (w+1)×Word (w+1))→List Piece
  | _,[]=>[]
  | m,(a,b)::xs=>item w a b m::items w (finish m (word (w+1) a.val b.val true)) xs
def answer (w:ℕ) (xs:List (Word (w+1)×Word (w+1))):List Digit:=
  xs.flatMap (fun xy=>tag true (encode _ (xy.1+xy.2))++tag true (encode _ (xy.1-xy.2)))
theorem delivered (w:ℕ) (xs:List (Word (w+1)×Word (w+1))) (m:Mode):
    packed (items w m xs)=bytes m (words (w+1) xs) ∧ result_ (items w m xs)=answer w xs:=by
  induction xs generalizing m with
  | nil=>exact ⟨rfl,rfl⟩
  | cons xy xs ih=>
    obtain ⟨a,b⟩:=xy
    have rest:=ih (finish m (word (w+1) a.val b.val true))
    constructor
    · change block true (item w a b m).content++packed (items w _ xs)=bytes m (word (w+1) a.val b.val true++words (w+1) xs)
      rw [content_item,marked,rest.1,append_bytes]
    · change both (item w a b m)++result_ (items w _ xs)=_++answer w xs
      rw [item_result,rest.2]

theorem stage_file (w:ℕ) (xs:List (Word (w+1)×Word (w+1))):
    let src:=bytes entry (words (w+1) xs)
    let f:=sym (none:Port) src;let end_:=config trans f f ⟨stop,src.length,src.length,answer w xs⟩
    ∃t≤4*src.length+1,run printer (config trans f f (frame false true 0 0 [])) t=end_ ∧
      printer.table[code (read end_)]=none:=by
  have all_:=physical (items w entry xs);rw [(delivered w xs entry).1,(delivered w xs entry).2] at all_
  exact all_

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Interleave
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Interleave.delivered
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Interleave.stage_file


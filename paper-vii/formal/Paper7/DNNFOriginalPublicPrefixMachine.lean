import Paper7.DNNFOriginalPublicPrefixScanner
import Paper7.WordMultiTapeCounterRawStream
import Paper7.WordMultiTapeMeasuredJoin

/-! The true original bit file is the sole input. After scanning, the
prefix bits occupy the low output track, and a distinct occupied track
makes every zero bit distinguishable from the blank outside the file. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.PrefixFile
open OrdinarySource BitStream WordSimulation WordSimulation.MultiTape CounterCode Stmt SourceTape SourceTape.BagSource
open DefinitionalCNF

def ignore (_ : Raw.Input) : Stmt (Option Bool) 7:=.skip
def glyph (s : Option Bool) (j : Fin 8) : Bool:=if j=0 then s.getD false else if j=2 then s.isSome else false
def send:=Fold.Replay.device (Raw.bits ignore) (Raw.bits scan) Raw.alphabet glyph none ignore scan
def input (xs : List Raw.Input):=Fold.Replay.start (Raw.bits ignore) (Raw.bits scan) 7 Raw.alphabet xs
def image_ (xs : List Raw.Input) (a w : ℕ) (ys : List Bool):=Fold.Replay.snapshot (Raw.bits scan) Raw.alphabet glyph none scan xs xs.length
  (state .done a ys.length w (ys.map some))
def pos : Fin 9:=Fin.last 8
def allowance (L a w : ℕ):=3*(a+w+L)+cost L a w+6
def envelope (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=Raw.file (addressWidth m) w (payload s F)

theorem start_store : state .tree 0 0 0 []=Fold.Replay.zero (Option Bool) 7:=by
  apply Store.mk.injEq .. |>.mpr;refine ⟨?_,rfl⟩;funext i;fin_cases i <;> rfl

theorem idle (xs : List Raw.Input) (s:Store (Option Bool) 7) : Fold.Pass ignore s xs (2*xs.length) s:=by
  induction xs with
  | nil=>simpa using Fold.Pass.nil (code:=ignore) s
  | cons x xs ih=>simpa only [List.length_cons,Nat.mul_succ,show (1+1)+2*xs.length=2*xs.length+2 from by omega] using
      Fold.Pass.cons (x:=x) (Does.skip s : Does (ignore x) s 1 s) ih

theorem image_bits (xs : List Raw.Input) (a w : ℕ) (ys : List Bool) :
    (image_ xs a w ys).head pos=ys.length ∧
      ∀z,(image_ xs a w ys).tape pos z=glyph (Streaming.sym none (ys.map some) z):=by
  constructor
  · change ((ys.map some).length:ℤ)=ys.length;rw [List.length_map]
  · intro z;rfl

theorem raw_send (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    let a:=addressWidth m
    let xs:=envelope s F w
    let V:=image_ xs a w (preorder s)
    ∃t,t≤allowance (payload s F).length a w ∧ let R:=run send (input xs) t
      R.head=V.head ∧ R.tape=V.tape ∧ send.table.get (code (read R))=none:=by
  let xs:=envelope s F w
  obtain ⟨u,hu,trace_⟩:=passes s F w
  rw [start_store] at trace_
  obtain ⟨t,ht,heads,tapes_,halt⟩:=Fold.Replay.physical (Raw.bits ignore) (Raw.bits scan) Raw.alphabet glyph none
    (by funext j;simp [glyph]) ignore scan (Raw.fit ignore) (Raw.fit scan) xs (idle xs _) trace_
  have len : xs.length=addressWidth m+w+(payload s F).length:=by simp [xs,envelope,Raw.file,Nat.add_assoc]
  refine ⟨t,?_,heads,tapes_,halt⟩
  rw [len] at ht;unfold allowance;omega

def blank (x : Fin 8→Bool):=!x 2
def seek:=RewindWindow.machine pos blank
def control:=RewindWindow.glyph .skip
def rewinder:=Sequential.machine send seek control
def fromFile (xs : List Raw.Input):=Sequential.leftState control (input xs)
def rewound (xs : List Raw.Input) (a w : ℕ) (ys : List Bool):=RewindWindow.frame (image_ xs a w ys) pos .done 0

theorem restored (xs : List Raw.Input) (a w : ℕ) (ys : List Bool) :
    let V:=image_ xs a w ys
    let Z:=rewound xs a w ys
    run seek (Sequential.transfer control V) (ys.length+2)=Z ∧ seek.table.get (code (read Z))=none:=by
  obtain ⟨head,bytes⟩:=image_bits xs a w ys
  let V:=image_ xs a w ys
  have occupied (j : ℕ) (h : j<ys.length):blank (V.tape pos j)=false:=by
    rw [bytes]
    simp [blank,glyph,Streaming.sym,List.getElem?_map,List.getElem?_eq_getElem h]
  have left : blank (V.tape pos (-1))=true:=by rw [bytes];rfl
  obtain ⟨ran,st⟩:=RewindWindow.open_recover V pos blank ys.length head occupied left
  rw [ran] at st
  exact ⟨ran,st⟩

theorem ready (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    let a:=addressWidth m
    let xs:=envelope s F w
    let V:=rewound xs a w (preorder s)
    ∃t,t≤allowance (payload s F).length a w+(preorder s).length+3 ∧ let R:=run rewinder (fromFile xs) t
      R.head=V.head ∧ R.tape=V.tape ∧ rewinder.table.get (code (read R))=none:=by
  let xs:=envelope s F w
  let img:=image_ xs (addressWidth m) w (preorder s)
  let dst:=rewound xs (addressWidth m) w (preorder s)
  obtain ⟨u,hu,heads,tapes_,halt⟩:=raw_send s F w
  have transfer : Sequential.transfer control (run send (input xs) u)=Sequential.transfer control img:=by
    apply Config.mk.injEq .. |>.mpr;exact ⟨rfl,heads,tapes_⟩
  obtain ⟨run_,stop⟩:=restored xs (addressWidth m) w (preorder s)
  obtain ⟨t,ht,end_,final_⟩:=Sequential.joined send seek control control (input xs) u ((preorder s).length+2)
    (Sequential.transfer control img) dst halt transfer run_ stop
  exact ⟨t,by omega,congrArg Config.head final_,congrArg Config.tape final_,end_⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.PrefixFile
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.PrefixFile.ready

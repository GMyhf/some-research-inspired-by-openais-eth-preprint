import Paper7.WordMultiTapeCounterStream
import Paper7.WordMultiTapeOpenRewind
import Paper7.WordMultiTapeComposition

/-! Rewind the actual token input of a counter fold and resume a second
ordinary fold with all numeric heads and the append stream intact. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Fold.Replay
open Streaming Stmt

def focus (k : ℕ) : Fin ((k+1)+1):=(Fin.last k).castSucc
def empty (alpha : Alphabet (Option X) B) (v : Fin B→Bool):=(alpha.get v).isNone
def stage (r : ℕ) (alpha : Alphabet (Option X) (b+1)) (out : Z→Fin (b+1)→Bool) (blank : Z) (f : X→Stmt Z k):=
  Fold.machine (compiler r alpha out blank) (assembled r f)
def begin_ (r : ℕ):=(Stmt.control r).put (index r 0)
def snapshot (r : ℕ) (alpha : Alphabet (Option X) (b+1)) (out : Z→Fin (b+1)→Bool) (blank : Z) (f : X→Stmt Z k)
    (xs : List X) (p : ℤ) (s : Store Z k):=
  Fold.frame (compiler r alpha out blank) (assembled r f) (disk xs) p (s.atPC (index r 0))
def rewind (k : ℕ) (alpha : Alphabet (Option X) (b+1)):=RewindWindow.machine (focus k) (empty alpha)
def seek:=RewindWindow.glyph .skip

theorem at_source (r : ℕ) (alpha : Alphabet (Option X) (b+1)) (out : Z→Fin (b+1)→Bool) (blank : Z) (f : X→Stmt Z k)
    (xs : List X) (p : ℤ) (s : Store Z k) (z : ℤ) :
    (snapshot r alpha out blank f xs p s).head (focus k)=p ∧
    (snapshot r alpha out blank f xs p s).tape (focus k) z=alpha.put (disk xs z):=by
  simp [snapshot,frame,Cursors.frame,state,focus,tapes,driver,letters,compiler]

theorem rewound (r : ℕ) (alpha : Alphabet (Option X) (b+1)) (out : Z→Fin (b+1)→Bool) (blank : Z) (f : X→Stmt Z k) (xs : List X) (s : Store Z k) :
    let C:=snapshot r alpha out blank f xs xs.length s
    let R:=run (rewind k alpha) (Sequential.transfer seek C) (xs.length+2)
    R=RewindWindow.frame C (focus k) .done 0 ∧ (rewind k alpha).table.get (code (read R))=none := by
  let C:=snapshot r alpha out blank f xs xs.length s
  have read_ (z : ℤ) : C.tape (focus k) z=alpha.put (disk xs z):=(at_source r alpha out blank f xs xs.length s z).2
  have complete_ (j : ℕ) (h : j<xs.length) : empty alpha (C.tape (focus k) j)=false:=by simp [read_,empty,alpha.exact,disk,List.getElem?_eq_getElem h]
  have left : empty alpha (C.tape (focus k) (-1))=true:=by simp [read_,empty,alpha.exact,disk]
  exact RewindWindow.open_recover C (focus k) (empty alpha) xs.length (at_source r alpha out blank f xs xs.length s 0).1 complete_ left

theorem handoff (r u : ℕ) (alpha : Alphabet (Option X) (b+1)) (out : Z→Fin (b+1)→Bool) (blank : Z) (f g : X→Stmt Z k)
    (xs : List X) (s : Store Z k) :
    let first:=snapshot r alpha out blank f xs xs.length s
    Sequential.transfer (begin_ u) (RewindWindow.frame first (focus k) .done 0)=snapshot u alpha out blank g xs 0 s := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,rfl⟩
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · have disjoint : Fin.last (k+1)≠(Fin.last k).castSucc:=by intro eq;have i:=congrArg Fin.val eq;change k+1=k at i;omega
    simp [RewindWindow.frame,snapshot,frame,Cursors.frame,focus,disjoint,state,Store.atPC]
  · refine Fin.lastCases ?_ (fun j=>?_) j <;> simp [RewindWindow.frame,snapshot,frame,Cursors.frame,focus,state,Store.atPC]

end Paper7.WordSimulation.MultiTape.CounterCode.Fold.Replay
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.Replay.handoff

import Paper7.WordMultiTapeCounterTwoPass
import Paper7.WordMultiTapePreset

/-! The two-pass input device starts with all heads zero and every work
tape blank. Its one preparatory transition physically writes each origin
mark, preserving all user symbols. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Fold.Replay
open Streaming Stmt

def stamps (k B : ℕ) : Fin ((k+1)+1)→Option (Fin B→Bool):=Fin.lastCases none (Fin.lastCases none (fun _=>some (fun _=>true)))
def media (k : ℕ) (alpha : Alphabet (Option X) B) (xs : List X) : Fin ((k+1)+1)→ℤ→Fin B→Bool:=
  Fin.lastCases (fun _ _=>false) (Fin.lastCases (fun z=>alpha.put (disk xs z)) (fun _ _ _=>false))
def raw (k : ℕ) (alpha : Alphabet (Option X) B) (xs : List X) : Config 1 ((k+1)+1) B:=⟨fun _=>false,fun _=>0,media k alpha xs⟩
def zero (Z : Type) (k : ℕ) : Store Z k:=⟨fun _=>0,[]⟩
def boot (r u : ℕ):=Sequential.registers false (Sequential.registers false (begin_ r) seek) (begin_ u)
def device (r u : ℕ) (alpha : Alphabet (Option X) (b+1)) (out : Z→Fin (b+1)→Bool) (blank : Z) (f g : X→Stmt Z k):=
  Sequential.machine (Preset.machine (stamps k (b+1))) (both r u alpha out blank f g) (boot r u)
def start (r u k : ℕ) (alpha : Alphabet (Option X) B) (xs : List X):=Sequential.leftState (boot r u) (raw k alpha xs)

theorem prepared (r u : ℕ) (alpha : Alphabet (Option X) (b+1)) (out : Z→Fin (b+1)→Bool) (blank : Z) (clean : out blank=fun _=>false)
    (f : X→Stmt Z k) (xs : List X) :
    Sequential.transfer (boot r u) (Preset.paint (stamps k (b+1)) (raw k alpha xs))=initial r u alpha out blank f xs (zero Z k) := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp [Sequential.leftState,snapshot,frame,Cursors.frame,state,zero,Store.atPC,raw,Preset.paint]
    · refine Fin.lastCases ?_ (fun l=>?_) j <;> simp [Sequential.leftState,snapshot,frame,Cursors.frame,state,zero,Store.atPC,raw,Preset.paint]
  · funext i z h
    change (if z=0 then (stamps k (b+1) i).getD (media k alpha xs i z) h else media k alpha xs i z h)=_
    by_cases at0:z=0
    · subst z
      refine Fin.lastCases ?_ (fun j=>?_) i
      · simp [stamps,media,Sequential.leftState,snapshot,frame,Cursors.frame,driver,compiler,state,Store.atPC,zero,Streaming.sym,clean]
      · refine Fin.lastCases ?_ (fun j=>?_) j <;> simp [stamps,media,Sequential.leftState,snapshot,frame,Cursors.frame,driver,compiler,letters,tapes,origin]
    · rw [if_neg at0]
      refine Fin.lastCases ?_ (fun j=>?_) i
      · simp [media,Sequential.leftState,snapshot,frame,Cursors.frame,driver,compiler,state,Store.atPC,zero,Streaming.sym,clean]
      · refine Fin.lastCases ?_ (fun j=>?_) j <;> simp [media,Sequential.leftState,snapshot,frame,Cursors.frame,driver,compiler,letters,tapes,origin,at0]

theorem physical (r u : ℕ) (alpha : Alphabet (Option X) (b+1)) (out : Z→Fin (b+1)→Bool) (blank : Z) (clean : out blank=fun _=>false)
    (f g : X→Stmt Z k) (fc : ∀x,(f x).size<2^r) (gc : ∀x,(g x).size<2^u) (xs : List X) {m t : Store Z k}
    (measure : Pass f (zero Z k) xs n m) (generate : Pass g m xs h t) :
    ∃v,v≤n+xs.length+h+6 ∧ let R:=run (device r u alpha out blank f g) (start r u k alpha xs) v
      let dest:=snapshot u alpha out blank g xs xs.length t
      R.head=dest.head ∧ R.tape=dest.tape ∧ (device r u alpha out blank f g).table.get (code (read R))=none := by
  let L:=Preset.machine (stamps k (b+1))
  let R:=both r u alpha out blank f g
  let C:=raw k alpha xs
  have one : run L C 1=Preset.paint (stamps k (b+1)) C:=Preset.one _ C rfl
  have stop : L.table.get (code (read (run L C 1)))=none:=by simp only [one];exact Preset.stopped .. 
  have setup : Sequential.transfer (boot r u) (run L C 1)=initial r u alpha out blank f xs (zero Z k):=by rw [one];exact prepared r u alpha out blank clean f xs
  obtain ⟨v,hv,heads,tapes_,finish⟩:=executed r u alpha out blank f g fc gc xs measure generate
  have lastStop : R.table.get (code (read (run R (Sequential.transfer (boot r u) (run L C 1)) v)))=none:=by simp only [setup];exact finish
  obtain ⟨j,hj,halt,end_⟩:=Sequential.stopped_composition L R (boot r u) (boot r u) C 1 v stop lastStop
  rw [setup] at end_
  exact ⟨j,by omega,(congrArg Config.head end_).trans heads,(congrArg Config.tape end_).trans tapes_,halt⟩

end Paper7.WordSimulation.MultiTape.CounterCode.Fold.Replay
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.Replay.physical

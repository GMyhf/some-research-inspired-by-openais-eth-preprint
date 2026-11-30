import Paper7.WordMultiTapeCounterGuardedFile

/-! The joint two-pass parser, evaluator and guarded writer acquires a
standard occupied-zero/occupied-one output on an ordinary two-track
tape. Its final physical head is zero, including for an empty file. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Fold.Replay
open Streaming Stmt Interpreter RecordSource CircuitLanguages.Preparation Paper7.CircuitLanguages Paper7.CircuitLanguages.Relativized

def dual (r u : ℕ) (alpha : Alphabet (Option X) 8) (f g : X→Stmt Sym k):=TrackPairs.machine (b:=4) (evaluator r u alpha f g)
def dualSeed (r u k : ℕ) (alpha : Alphabet (Option X) 8) (xs : List X):=TrackPairs.media (b:=4) (source r u k alpha xs (fun _=>false))
def dualPort (k : ℕ):=TrackPairs.index ((Physical.Producer.rear (k+1)).slot 4) (0:Fin 4)
def homeBuilder (r u : ℕ) (alpha : Alphabet (Option X) 8) (f g : X→Stmt Sym k):=
  FamilyFile.Home.physical (dual r u alpha f g) (dualPort k) (dualSeed r u k alpha []).register
def homeSeed (r u k : ℕ) (alpha : Alphabet (Option X) 8) (xs : List X):=FamilyFile.Home.initial (dualSeed r u k alpha xs) (dualPort k)
def homePort (k : ℕ):=FamilyFile.Home.port (dualPort k)

theorem ordinary_heads (r u k : ℕ) (alpha : Alphabet (Option X) 8) (xs : List X) (i : Fin (k+1+5)):
    (source r u k alpha xs (fun _=>false)).head i=0:=by
  change ((Physical.Producer.front (k+1)).lookup i).elim 0 (fun _=>0)=0
  cases (Physical.Producer.front (k+1)).lookup i <;> rfl

set_option maxRecDepth 8192 in
theorem home_run (r u : ℕ) (alpha : Alphabet (Option X) 8) (f g : X→Stmt Sym k)
    (fc:∀x,(f x).size<2^r) (gc:∀x,(g x).size<2^u) (xs : List X) (rs : List Row) (pairs : List (ℕ×ℕ))
    {middle final_ : Store Sym k} (one:Pass f (zero Sym k) xs a middle) (two:Pass g middle xs b final_)
    (bytes:final_.out=RecordSource.file (records rs pairs)):
    let ys:=Guarded.fields (rows 0 (fun _=>false) rs) 0 pairs
    ∃t,t≤16*(a+xs.length+b+2)+44 ∧ let R:=run (homeBuilder r u alpha f g) (homeSeed r u k alpha xs) t
      (homeBuilder r u alpha f g).table.get (code (read R))=none ∧ R.head (homePort k)=0 ∧
      ∀z b,R.tape (homePort k) z b=RawWriter.sourceCell (Fields.word ys) z b:=by
  let ys:=Guarded.fields (rows 0 (fun _=>false) rs) 0 pairs
  obtain ⟨v,vc,head,bits,halt⟩:=guarded_run r u alpha f g fc gc xs (fun _=>false) rs pairs one two bytes
  let M:=dual r u alpha f g
  let C:=dualSeed r u k alpha xs
  let out:=dualPort k
  let R:=run M C v
  let T:=run (evaluator r u alpha f g) (source r u k alpha xs (fun _=>false)) v
  have sim:R=TrackPairs.media (b:=4) T:=TrackPairs.run_exact ..
  have stop:M.table.get (code (read R))=none:=by rw [sim];exact (TrackPairs.stopped _ _).mpr halt
  have start_:C.head out=0:=ordinary_heads ..
  have end_:R.head out=ys.length:=by
    rw [sim];change T.head (TrackPairs.coordinates (dualPort k)).1=_
    rw [dualPort,TrackPairs.coordinates_index];exact head
  have good:∀i : Fin ys.length,R.tape out i.val 0=ys.get i:=by
    intro i;rw [sim];change T.tape (TrackPairs.coordinates (dualPort k)).1 i.val (TrackPairs.index (TrackPairs.coordinates (dualPort k)).2 (0:Fin 2))=_
    rw [dualPort,TrackPairs.coordinates_index];change T.tape _ i.val (TrackPairs.index (0:Fin 4) (0:Fin 2))=_
    rw [show TrackPairs.index (0:Fin 4) (0:Fin 2)=(0:Fin 8) by decide];exact bits i
  have reached:=(reach M C v out).2;change R.head out≤C.head out+(v:ℤ) at reached
  rw [end_,start_] at reached
  obtain ⟨t,ht,stopped,position,file_⟩:=FamilyFile.Home.executed M C out ys v start_ stop end_ good
  exact ⟨t,by omega,stopped,position,file_⟩

end Paper7.WordSimulation.MultiTape.CounterCode.Fold.Replay
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.Replay.home_run

import Paper7.CircuitLanguageTrackPairs
import Paper7.NativeDfsFileCallSpace

/-! A static permutation may group different pairs of tracks on each original
tape. Each pair has a real two-track tape. All copies of an original head move
in lockstep, and no source step pays for an interpreted clock. -/
namespace Paper7.QuadraticVerifier.BackdoorCount.TrackChart
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape TrackPairs
structure Plan (k B:ℕ) where
  tape:Fin k≃Fin k
  track:Fin k→(Fin B≃Fin B)

def media (p:Plan k B) (C:Config q k B):Config q k B:=
  ⟨C.register,fun i=>C.head (p.tape i),fun i z h=>C.tape (p.tape i) z (p.track i h)⟩
def probe (p:Plan k B) (v:Query q k B→Bool):Query q k B→Bool:=
  Sum.elim (v ∘ Sum.inl) (fun ⟨j,h⟩=>let i:=p.tape.symm j;v (.inr (i,(p.track i).symm h)))
def action (p:Plan k B) (a:Action q k B):Action q k B:=
  ⟨a.register,fun i h=>a.write (p.tape i) (p.track i h),fun i=>a.move (p.tape i)⟩
def machine (p:Plan k B) (M:Machine q k B):Machine q k B:=
  ⟨Vector.ofFn (fun i=>(M.table[code (probe p (decodeKey i))]).map (action p))⟩
theorem readable (p:Plan k B) (C:Config q k B):probe p (read (media p C))=read C:=by
  funext j;rcases j with i|⟨r,h⟩
  · rfl
  · change C.tape (p.tape (p.tape.symm r)) (C.head (p.tape (p.tape.symm r))) ((p.track _) ((p.track _).symm h))=_
    simp only [Equiv.apply_symm_apply];rfl
theorem fetch (p:Plan k B) (M:Machine q k B) (C:Config q k B):
    (machine p M).table[code (read (media p C))]=(M.table[code (read C)]).map (action p):=by
  change (Vector.ofFn _)[(code (read (media p C))).val]=_;rw [Vector.getElem_ofFn]
  change (M.table.get (code (probe p (decodeKey (code (read (media p C))))))).map (action p)=_
  rw [decode_code,readable];rfl
theorem stopped (p:Plan k B) (M:Machine q k B) (C:Config q k B):
    (machine p M).table[code (read (media p C))]=none ↔ M.table[code (read C)]=none:=by
  rw [fetch,Option.map_eq_none_iff]
theorem one (p:Plan k B) (M:Machine q k B) (C:Config q k B):step (machine p M) (media p C)=media p (step M C):=by
  cases hit:M.table[code (read C)] with
  | none=>rw [halted _ _ ((stopped p M C).mpr hit),halted _ _ hit]
  | some a=>unfold step result;rw [fetch,hit];rfl
theorem iterated (p:Plan k B) (M:Machine q k B) (C:Config q k B) (t:ℕ):run (machine p M) (media p C) t=media p (run M C t):=by
  induction t with
  | zero=>rfl
  | succ t ih=>rw [run,ih,one,run]

def binary (p:Plan k (b*2)) (M:Machine q k (b*2)) (ctrl:Fin q→Bool) (tag:Fin q):Decider:=
  ⟨q,k*b,TrackPairs.machine (machine p M),ctrl,tag⟩
theorem returned (p:Plan k (b*2)) (M:Machine q k (b*2)) (ctrl:Fin q→Bool) (tag:Fin q) (C:Config q k (b*2)) (x y:Input)
    (port:Fin k) (field:Fin b) (t W:ℕ) (boot:media p C=TrackPairs.raw ctrl x)
    (halt:M.table[code (read (run M C t))]=none) (home:(run M C t).head (p.tape port)=0)
    (bytes:∀z h,(run M C t).tape (p.tape port) z (p.track port (TrackPairs.index field h))=Relativized.RawWriter.sourceCell y z h)
    (span:RankReduction.Physical.Walsh.Replay.Contained M C t W):
    NativeDfsControl.FileCall.Returns (binary p M ctrl tag) (TrackPairs.index port field) x y t W:=by
  let D:=binary p M ctrl tag
  have eq_ (n:ℕ):run D.machine (D.initial x) n=TrackPairs.media (media p (run M C n)):=by
    change run (TrackPairs.machine _) (D.initial x) n=_
    rw [show D.initial x=TrackPairs.media (TrackPairs.raw ctrl x) from TrackPairs.initial _ ctrl tag x,←boot,TrackPairs.run_exact,iterated]
  refine ⟨?_,?_,?_,?_⟩
  · change D.machine.table[code (read (run D.machine (D.initial x) t))]=none;rw [eq_]
    exact (TrackPairs.stopped ..).mpr ((stopped ..).mpr halt)
  · change (run D.machine (D.initial x) t).head _=0;rw [eq_]
    simpa only [TrackPairs.media,TrackPairs.coordinates_index,media] using home
  · intro z h;change (run D.machine (D.initial x) t).tape _ z h=_;rw [eq_]
    simpa only [TrackPairs.media,TrackPairs.coordinates_index,media] using bytes z h
  · intro j hj i;change -(W:ℤ)≤(run D.machine (D.initial x) j).head i ∧ _;rw [eq_]
    exact span j hj (p.tape (TrackPairs.coordinates i).1)

end Paper7.QuadraticVerifier.BackdoorCount.TrackChart
#print axioms Paper7.QuadraticVerifier.BackdoorCount.TrackChart.returned


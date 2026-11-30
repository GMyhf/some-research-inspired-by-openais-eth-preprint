import Paper7.NormalBarrierQuotientStreamMachine

/-! Exact address and bit invariants for the append head and the restored
state file, including the two data bits read by the finite controller. -/
namespace Paper7.NormalBarrier.QuotientRecovery.Collection.Stream
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages
open CircuitLanguages.Preparation.Scratch CircuitLanguages.Preparation.Scratch.Map
open NativeDfsControl.Exchange.Controller Relativized Relativized.Counter
open WalshTape.Repeat (fetch step_from)

def localFile (m : Worker) (r : Fin m.q → Bool) (x : Word) (p : ℤ) : Config m.q m.k 2 :=
  ⟨r,fun i => if i=m.src then p else 0,
    fun i z b => if i=m.src then RawWriter.sourceCell (Fields.word x) z b else false⟩
def stream (xs : Word) : Tape := outTape xs.reverse
def record_ (sample last : Bool) (x : Word) := source true (sample::last::x)
def at_ (m : Worker) (ph : Phase) (r : Fin m.q → Bool) (x : Word) (p : ℤ) (xs : Word) (j : ℤ) :=
  frame ph (localFile m r x p) j (stream xs)

theorem localMove (m : Worker) (r : Fin m.q → Bool) (x : Word) (p : ℤ) (d : Fin 3) :
    let C := localFile m r x p
    applyAction (shift m (read C) d) C = localFile m m.entry_ x (p+displacement d) := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    by_cases hi : i=m.src <;> simp [localFile,shift,hi,displacement]
  · funext i z b
    by_cases hi : i=m.src <;> by_cases hp : z=p <;>
      simp [localFile,shift,stationary,WordSimulation.MultiTape.read,hi,hp]

theorem append_bit (xs : Word) (bit : Bool) :
    put (stream xs) (xs.length:ℤ) (dataBit bit) = stream (xs++[bit]) := by
  funext z b
  simp only [put,stream,List.reverse_append,List.reverse_singleton,List.singleton_append,outTape,List.length_reverse]
  rfl

theorem moved (m : Worker) (ph next : Phase) (r : Fin m.q → Bool) (x : Word) (p : ℤ) (xs : Word) (j : ℤ)
    (ds dl : Fin 3) (go_ : let v := read (localFile m r x p)
      dispatch m ph v (stream xs j) = some (emit (shift m v ds) next (stream xs j) dl)) :
    step (machine m) (at_ m ph r x p xs j) =
      at_ m next m.entry_ x (p+displacement ds) xs (j+displacement dl) := by
  have go := (command m ph (localFile m r x p) j (stream xs)).trans go_
  rw [at_,step_from go,act,localMove,keep]
  rfl

theorem read_bit (m : Worker) (r : Fin m.q → Bool) (x : Word) (p : ℤ) :
    read (localFile m r x p) (.inr (m.src,0)) = RawWriter.sourceCell (Fields.word x) p 0 := by
  simp [WordSimulation.MultiTape.read,localFile]

theorem sample_here (a b : Bool) (x : Word) : RawWriter.sourceCell (Fields.word (record_ a b x)) 3 0 = a :=
  (raw_here [true,true,true] ([true,b]++pairs x++[false]) a).1
theorem last_here (a b : Bool) (x : Word) : RawWriter.sourceCell (Fields.word (record_ a b x)) 5 0 = b :=
  (raw_here [true,true,true,a,true] (pairs x++[false]) b).1

theorem written (m : Worker) (r : Fin m.q → Bool) (a b : Bool) (x xs : Word) :
    step (machine m) (at_ m 3 r (record_ a b x) 3 xs xs.length) =
      at_ m 4 m.entry_ (record_ a b x) 4 (xs++[a]) (xs++[a]).length := by
  let C := localFile m r (record_ a b x) 3
  have eq_ : read C (.inr (m.src,0)) = a := (read_bit ..).trans (sample_here a b x)
  have go : fetch (machine m) (frame 3 C xs.length (stream xs)) =
      some (emit (shift m (read C) 2) 4 (dataBit a) 2) := by
    rw [command]
    change some (emit (shift m (read C) 2) 4 (dataBit (read C (.inr (m.src,0)))) 2) = _
    rw [eq_]
  change step (machine m) (frame 3 C xs.length (stream xs)) = _
  rw [step_from go,act,append_bit]
  dsimp only [C]
  rw [localMove]
  simp only [at_,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
  rfl

def Walk (m : Worker) (a b : Config (12+m.q) (m.k+1) 2) (n : ℕ) := run (machine m) a n = b
theorem then_ {m : Worker} {a b c : Config (12+m.q) (m.k+1) 2} {n u : ℕ}
    (h : Walk m a b n) (g : Walk m b c u) : Walk m a c (n+u) := by
  change run _ _ (n+u) = _
  rw [Sequential.run_add,show run (machine m) a n = b from h]
  exact g

end Paper7.NormalBarrier.QuotientRecovery.Collection.Stream

#print axioms Paper7.NormalBarrier.QuotientRecovery.Collection.Stream.written

import Paper7.QuadraticVerifierPhysicalRelayChainMedia

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Chain
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages
open Walsh Loader

def front (F : Family 2) (M : Machine q k 2) (o : Fin k):=Placement.machine (send F o) two M
def rear (F : Family 2) (k : ℕ):=Placement.machine (recv F k) tracks (Loader.device F)
def machine (F : Family 2) (M : Machine q k 2) (o : Fin k):=Sequential.machine (front F M o) (rear F k) (Loader.initial F []).register
def boot (F : Family 2) (o : Fin k) (C : Config q k 2):=Sequential.leftState (Loader.initial F []).register (stage F o C)
def output (F : Family 2) (k : ℕ):=(recv F k).slot (Loader.outputPort F)

theorem run_file (F : Family 2) (M : Machine q k 2) (C : Config q k 2) (o : Fin k) (xs : List Event) (v t space a len : ℕ)
    (answer : List Bool) (home:∀i,C.head i=0)
    (halt:M.table.get (code (read (run M C v)))=none) (at0:(run M C v).head o=0)
    (bytes:∀z b,(run M C v).tape o z b=Relativized.RawWriter.sourceCell (Fields.word (binary xs)) z b)
    (solver:Loader.Answer (Loader.device F) (Loader.initial F xs) (Loader.outputPort F) 0 t space a len answer):
    ∃u,u≤v+1+t ∧ Loader.Answer (machine F M o) (boot F o C) (output F k) 0 u (v+1+(v+space)) a len answer:=by
  let initial_:=stage F o C;let result_:=stage F o (run M C v);let X:=enter F o (run M C v);let Y:=run (rear F k) X t
  have finish:run (front F M o) initial_ v=result_:=Placement.run_fill ..
  have ending:(front F M o).table[code (read (run (front F M o) initial_ v))]=none:=by
    rw [finish];apply (Placement.stopped_exact (send F o) two M result_).mpr
    rw [show Placement.restrict (send F o) two result_=run M C v from Placement.restrict_fill ..];exact halt
  have startup:=receives F o (run M C v) xs at0 bytes
  obtain ⟨fits,stopped,zero,bits⟩:=solver
  have sim:Placement.restrict (recv F k) tracks Y=run (Loader.device F) (Loader.initial F xs) t:=
    (Placement.run_exact (recv F k) tracks (Loader.device F) X t).trans (congrArg (fun D=>run (Loader.device F) D t) startup)
  have stopR:(rear F k).table.get (code (read Y))=none:=by apply (Placement.stopped_exact (recv F k) tracks (Loader.device F) Y).2;rw [sim];exact stopped
  have begin_ (i):initial_.head i=0:=by
    change ((send F o).lookup i).elim 0 C.head=0
    cases (send F o).lookup i <;>simp [home]
  have reach_:∀i,-(v:ℤ)≤X.head i ∧ X.head i≤(v:ℤ):=by
    intro i;have s:=reach (front F M o) initial_ v i;rw [begin_,finish,zero_sub,zero_add] at s;exact s
  have spaceR:Replay.Contained (rear F k) X t (v+space):=
    Replay.placed_space (recv F k) tracks (Loader.device F) X t v space reach_ (by rw [startup];exact fits)
  have usable:Replay.Contained (rear F k) (Sequential.transfer (Loader.initial F []).register (run (front F M o) initial_ v)) t (v+space):=by
    rw [finish];exact spaceR
  obtain ⟨u,fee,kept,exec⟩:=Replay.composed (front F M o) (rear F k) _ _ initial_ v t _ begin_ ending usable
  rw [finish] at exec
  change run (machine F M o) (boot F o C) u=Sequential.rightState result_.register Y at exec
  have halted:(machine F M o).table.get (code (read (run (machine F M o) (boot F o C) u)))=none:=by
    rw [exec];exact (Sequential.right_stopped (front F M o) (rear F k) _ result_.register Y).mpr stopR
  have h:=congrArg (fun D=>D.head (Loader.outputPort F)) sim
  have b:=congrArg (fun D=>NativeBinary.view (fun z=>D.tape (Loader.outputPort F) z 0) a len) sim
  refine ⟨u,fee,kept,halted,?_,?_⟩
  · rw [exec];exact h.trans zero
  · rw [exec];exact b.trans bits

end Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Chain
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Chain.run_file


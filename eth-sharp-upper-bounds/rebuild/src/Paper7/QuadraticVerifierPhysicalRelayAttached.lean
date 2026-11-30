import Paper7.QuadraticVerifierPhysicalRelayPorts
import Paper7.QuadraticVerifierPhysicalStreamCount

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open Walsh

def reader (F : Family 2):=Placement.machine (buffer F.recordPrinter.scratch) tracks hardware
def counter (F : Family 2):=Placement.machine (target F.recordPrinter.scratch) tracks (Replay.physical F.producer)
def device (F : Family 2):=Sequential.machine (reader F) (counter F) (ctrl F)
def initial (F : Family 2) (xs : List Event):=Sequential.leftState (ctrl F) (hosted F.recordPrinter.scratch (frame xs start))

def Answer (M : Machine q k B) (C : Config q k B) (o : Fin k) (h : Fin B) (t space a len : ℕ) (xs : List Bool):Prop:=
  let R:=run M C t
  Replay.Contained M C t space ∧ M.table.get (code (read R))=none ∧ R.head o=0 ∧ NativeBinary.view (fun z=>R.tape o z h) a len=xs

theorem initial_heads (F : Family 2) (xs : List Event) (i): (initial F xs).head i=0:=by
  change ((buffer F.recordPrinter.scratch).lookup i).elim 0 (frame xs start).head=0
  cases (buffer F.recordPrinter.scratch).lookup i with
  | none=>rfl
  | some q=>fin_cases q <;>rfl

theorem count (F : Family 2) (xs : List Event) (u width a len : ℕ) (answer : List Bool)
    (solver:Stream.CountRun F (requested xs) (NativeBinary.memory (payload xs)) u width a len answer):
    ∃t,t≤cost xs+1+u ∧ Answer (device F) (initial F xs) (outputPort F) 0 t (cost xs+1+(cost xs+width)) a len answer:=by
  let P:=F.recordPrinter.scratch;let c:=cost xs;let I:=hosted P (frame xs start);let J:=hosted P (frame xs (end_ xs))
  let X:=Sequential.transfer (ctrl F) J;let Y:=run (counter F) X u
  have receives:=executes xs
  have mid:run (reader F) I c=J:=(Placement.run_fill ..).trans (congrArg (hosted P) receives.1)
  have stops:(reader F).table[code (read (run (reader F) I c))]=none:=by
    rw [mid];apply (Placement.stopped_exact (buffer P) tracks hardware J).mpr
    rw [show Placement.restrict (buffer P) tracks J=frame xs (end_ xs) from Placement.restrict_fill ..];exact receives.2
  have joined:Placement.restrict (target P) tracks X=destination F xs:=loaded F xs
  obtain ⟨space,stop,at0,data⟩:=solver
  have same:Placement.restrict (target P) tracks Y=run (Replay.physical F.producer) (destination F xs) u:=
    (Placement.run_exact (target P) tracks (Replay.physical F.producer) X u).trans (congrArg (fun D=>run (Replay.physical F.producer) D u) joined)
  have endStop:(counter F).table.get (code (read Y))=none:=by
    apply (Placement.stopped_exact (target P) tracks (Replay.physical F.producer) Y).2;rw [same];exact stop
  have by_ (i):I.head i=0:=initial_heads F xs i
  have scope:∀i,-(c:ℤ)≤X.head i ∧ X.head i≤(c:ℤ):=by
    intro i;have h:=reach (reader F) I c i;rw [by_,mid,zero_sub,zero_add] at h;exact h
  have fits:Replay.Contained (counter F) X u (c+width):=
    Replay.placed_space (target P) tracks (Replay.physical F.producer) X u c width scope (by rw [joined];exact space)
  have rest:Replay.Contained (counter F) (Sequential.transfer (ctrl F) (run (reader F) I c)) u (c+width):=by rw [mid];exact fits
  obtain ⟨t,bill,capacity,final⟩:=Replay.composed (reader F) (counter F) (ctrl F) (ctrl F) I c u _ by_ stops rest
  rw [mid] at final
  change run (device F) (initial F xs) t=Sequential.rightState J.register Y at final
  have finish:(device F).table.get (code (read (run (device F) (initial F xs) t)))=none:=by
    rw [final];exact (Sequential.right_stopped (reader F) (counter F) (ctrl F) J.register Y).mpr endStop
  let o:=(Replay.rear (budget P)).slot 1
  have h:=congrArg (fun S=>S.head o) same
  have bits:=congrArg (fun S=>NativeBinary.view (fun z=>S.tape o z 0) a len) same
  refine ⟨t,bill,capacity,finish,?_,?_⟩
  · rw [final];exact h.trans at0
  · rw [final];exact bits.trans data

end Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader.count


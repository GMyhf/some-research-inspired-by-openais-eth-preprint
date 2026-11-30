import Paper7.CircuitBlocksFamilyInputMount

namespace Paper7.CircuitBlocks.Boundary.Socket
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Placement.Shared
open CircuitLanguages CircuitLanguages.Preparation QuadraticVerifier.RankReduction.Physical

def first (F:Family n) (s:FamilyFile.Selection n) (o:Fin k) (h:Fin B) (M:Machine q k B):=
  Placement.machine (plug F s o) (line h) M
def last (k B:ℕ) (F:Family n) (s:FamilyFile.Selection n):=
  Placement.machine (receiver (lanes F s) k) (receiver 2 B) (FamilyFile.machine F s)
def machine (F:Family n) (s:FamilyFile.Selection n) (o:Fin k) (h:Fin B) (M:Machine q k B):=
  Sequential.machine (first F s o h M) (last k B F s) (ctl F s)
def start (F:Family n) (s:FamilyFile.Selection n) (o:Fin k) (h:Fin B) (v:Fin n→ℕ) (C:Config q k B):=
  Sequential.leftState (ctl F s) (mount F s o h v C)

def File (F:Family n) (s:FamilyFile.Selection n) (o:Fin k) (h:Fin B) (M:Machine q k B)
    (C:Config q k B) (v:Fin n→ℕ) (t width:ℕ) (ys:List Bool):Prop:=
  let A:=machine F s o h M;let I:=start F s o h v C;let R:=run A I t
  let out:=(receiver (lanes F s) k).slot (FamilyFile.Home.port (FamilyFile.track F s))
  Walsh.Replay.Contained A I t width ∧ A.table.get (code (read R))=none ∧ R.head out=0 ∧
    ∀z b,R.tape out z ((receiver 2 B).slot b)=Relativized.RawWriter.sourceCell (Fields.word ys) z b

theorem connect (F:Family n) (s:FamilyFile.Selection n) (o:Fin k) (h:Fin B) (M:Machine q k B)
    (C:Config q k B) (v:Fin n→ℕ) (t W u:ℕ) (m:ℤ→Bool)
    (home:∀i,C.head i=0) (contained:Walsh.Replay.Contained M C t W) (stop:M.table.get (code (read (run M C t)))=none)
    (at0:(run M C t).head o=0) (bytes:∀z,(run M C t).tape o z h=m z)
    (post:let R:=run (FamilyFile.machine F s) (FamilyFile.boot F s v m) u;let out:=FamilyFile.Home.port (FamilyFile.track F s)
      (FamilyFile.machine F s).table.get (code (read R))=none ∧ R.head out=0 ∧
        ∀z b,R.tape out z b=Relativized.RawWriter.sourceCell (Fields.word (FamilyFile.result F s v m)) z b):
    ∃z,z≤t+1+u ∧ File F s o h M C v z (W+u) (FamilyFile.result F s v m):=by
  let A:=first F s o h M;let E:=last k B F s;let T:=plug F s o;let G:=line h
  let R:=receiver (lanes F s) k;let H:=receiver 2 B;let dev:=FamilyFile.machine F s
  let J:=mount F s o h v C;let X:=run M C t;let K:=mount F s o h v X;let L:=entered F s o h v X
  let Y:=run E L u;let start_:=FamilyFile.boot F s v m
  have lift:run A J t=K:=Placement.run_fill .. 
  have done_:A.table[code (read (run A J t))]=none:=by
    rw [lift];apply (Placement.stopped_exact T G M K).mpr
    rw [show Placement.restrict T G K=X from Placement.restrict_fill ..];exact stop
  have restricted:Placement.restrict R H L=start_:=received F s o h v X m at0 bytes
  have simulated:Placement.restrict R H Y=run dev start_ u:=by
    rw [show Placement.restrict R H Y=run dev (Placement.restrict R H L) u from Placement.run_exact ..,restricted]
  have stopped:E.table.get (code (read Y))=none:=by
    apply (Placement.stopped_exact R H dev Y).mpr
    change dev.table.get (code (read (Placement.restrict R H Y)))=none;rw [simulated];exact post.1
  have left_:Walsh.Replay.Contained A J t W:=by
    have prior:Walsh.Replay.Contained M (Placement.restrict T G J) t W:=by rw [show Placement.restrict T G J=C from Placement.restrict_fill ..];exact contained
    have h:=Walsh.Replay.placed_space T G M J t 0 W (fun i=>by rw [show J.head i=0 from mounted_heads F s o _ v C home i];simp) prior
    simpa only [Nat.zero_add] using h
  have right_:Walsh.Replay.Contained dev start_ u u:=by
    intro z hz i;have bounds:=reach dev start_ z i
    rw [show start_.head i=0 from Relay.printer_home ..] at bounds;exact ⟨by omega,by omega⟩
  have origin:∀i,-(W:ℤ)≤L.head i ∧ L.head i≤(W:ℤ):=by
    intro i;have h:=left_ t le_rfl i;rw [lift] at h;exact h
  have space:Walsh.Replay.Contained E L u (W+u):=Walsh.Replay.placed_space R H dev L u W u origin (by rw [restricted];exact right_)
  obtain ⟨z,time,bounds,run_⟩:=Walsh.Replay.sequential_space A E (ctl F s) (ctl F s) J t u W (W+u) left_ done_ (by rw [lift];exact space)
  rw [lift] at run_
  have state:run (machine F s o h M) (start F s o h v C) z=Sequential.rightState K.register Y:=run_
  have cap:max W (W+u)=W+u:=max_eq_right (Nat.le_add_right ..)
  rw [cap] at bounds
  let dest:=FamilyFile.Home.port (FamilyFile.track F s)
  refine ⟨z,time,bounds,?_,?_,?_⟩
  · rw [state];exact (Sequential.right_stopped A E (ctl F s) K.register Y).2 stopped
  · rw [state];exact (congrArg (fun t=>t.head dest) simulated).trans post.2.1
  · intro j b;rw [state];exact (congrArg (fun t=>t.tape dest j b) simulated).trans (post.2.2 j b)

end Paper7.CircuitBlocks.Boundary.Socket
#print axioms Paper7.CircuitBlocks.Boundary.Socket.connect


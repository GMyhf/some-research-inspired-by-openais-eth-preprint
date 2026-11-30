import Paper7.NativeDfsFileArguments
/-! Branch and update a self-delimiting state according to the real
remaining file length. All files may contain occupied zero cells. -/
noncomputable section
namespace Paper7.NativeDfsControl.Files
open NativeDfsControl.Parts NativeDfsNetwork.Directory.Creation.Assemble
open NativePhysicalSlots.Stream NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation

theorem dropOne {α:Type u} (b:α→Bool) (xs:α→Word):Prints (fun i=>b i::xs i) xs:=by
  apply primitive _ _ ((source.drop (.constant 1)).copy_);intro i
  let x:=b i::xs i;let n:=x.length
  have h:=((original x).split (xs:=[b i]) (ys:=xs i) (.constant 1) rfl).2
  exact (h.raise (Nat.le_succ _)).copied (n+1) (by have:=h.room;omega)

theorem if_empty_file {α:Type u} (a y z:α→Word):
    Prints (fun i=>pair (a i) (pair (y i) (z i))) (fun i=>if (a i).length=0 then y i else z i):=by
  let yes:=first (second source);let no:=second (second source)
  let cond:Rel 3:=.pure_ (.eq (first source).size.up (.constant 0))
  let act:=switch cond yes.copy_ no.copy_
  apply primitive _ _ (tagged source (tagged (second source) act));intro i
  let x:=pair (a i) (pair (y i) (z i));let n:=x.length
  have p:=pair_within (original x) (n+1) (n+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) (tagged (second source) act)
  have q:=pair_within p.2.2 (n+1) (n+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) act
  apply p.1.trans;apply q.1.trans
  rw [show act=switch cond yes.copy_ no.copy_ from rfl,switch_]
  let v:=extend (extend (fun _:Fin 1=>x.length) (a i).length) (y i).length
  have chk : cond.holds v (memory x) (n+1) ↔ (a i).length=0:=by
    change (first source).size.up.eval (extend (extend (fun _:Fin 1=>x.length) (a i).length) (y i).length)=0 ↔ _
    rw [Term.lifted,p.2.1.length_]
  by_cases zero:(a i).length=0
  · rw [if_pos (chk.mpr zero),if_pos zero];exact (q.2.1.raise (Nat.le_succ _)).copied (n+1) (by have:=q.2.1.room;omega)
  · rw [if_neg (fun h=>zero (chk.mp h)),if_neg zero];exact (q.2.2.raise (Nat.le_succ _)).copied (n+1) (by have:=q.2.2.room;omega)

theorem Prints.ifEmpty {α:Type u} {s a y z:α→Word} (cnt:Prints s a) (yes:Prints s y) (no:Prints s z):
    Prints s (fun i=>if (a i).length=0 then y i else z i):=
  (cnt.both (yes.both no)).then_ (if_empty_file a y z)

theorem Prints.first {α:Type u} {s a b:α→Word} (p:Prints s (fun i=>pair (a i) (b i))):Prints s a:=p.then_ (fst_ a b)
theorem Prints.second {α:Type u} {s a b:α→Word} (p:Prints s (fun i=>pair (a i) (b i))):Prints s b:=p.then_ (snd_ a b)

theorem Prints.tag {α:Type u} {s a:α→Word} (p:Prints s a) (b:Bool):Prints s (fun i=>b::a i):=
  (constant s [b]).append p

theorem Prints.successor {α:Type u} {s:α→Word} {n:α→ℕ} (p:Prints s (fun i=>tally (n i))):Prints s (fun i=>tally (n i+1)):=
  (p.tag true).congr (fun _=>(List.replicate_succ ..).symm)

theorem predecessor {α:Type u} (n:α→ℕ):Prints (fun i=>tally (n i+1)) (fun i=>tally (n i)):=by
  simpa only [tally,List.replicate_succ] using dropOne (fun _:α=>true) (fun i=>tally (n i))
end Paper7.NativeDfsControl.Files
#print axioms Paper7.NativeDfsControl.Files.Prints.ifEmpty

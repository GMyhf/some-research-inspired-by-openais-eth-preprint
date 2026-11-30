import Paper7.WilliamsHierarchyTransition

/-! The selected transition writes both represented tracks, moves each
head independently, and replaces the finite control. Its single
ordinary transducer is independent of tape count and control width. -/
noncomputable section
namespace Paper7.WilliamsHierarchy
open WordSimulation.MultiTape CircuitRace MainUniform MainUniform.Numbers MainUniform.Labels MainUniform.SumDispatch
open NativeDfsControl NativeDfsControl.Files

structure Shift where
  tape : Tape
  symbol : Cell
  dir : Fin 3
namespace Shift
def file (u:Shift):Word:=pair u.tape.file (pair (cell u.symbol) (tally u.dir.val))
theorem update:Computes file (fun u=>(u.tape.update u.symbol u.dir).file):=by
  have old:Computes file (Tape.file∘Shift.tape):=(copy file).computes.first
  have put:Computes file (fun u=>(u.tape.put u.symbol).file):=
    (old.then_ (Tape.left_file.computes.reindex Shift.tape)).both
      ((copy file).computes.second.first.append (old.then_ (Tape.tail_file.computes.reindex Shift.tape)))
  let y:=fun u:Shift=>u.tape.put u.symbol
  have d:N file (fun u=>u.dir.val):=(copy file).computes.second.second
  apply (Loops.choose (equals d (const file 0)) (put.then_ (Tape.leftward_file.computes.reindex y))
    (Loops.choose (equals d (const file 1)) put (put.then_ (Tape.rightward_file.computes.reindex y)))).congr
  intro u;rcases u with ⟨t,a,d⟩;fin_cases d <;>rfl
end Shift

structure Apply where
  q : ℕ
  k : ℕ
  s : Configuration q k
  a : Action q k 2
namespace Apply
def file (u:Apply):Word:=pair (tally u.k) (pair u.s.file (actionWord u.a))
abbrev Axis:=Item Apply.k
def axis:=key file (n:=Apply.k)
def shift (z:Axis):Shift:=⟨z.1.s.tapes z.2,ofGlyph (z.1.a.write z.2),z.1.a.move z.2⟩
theorem readAxis:Computes axis (Shift.file∘shift):=by
  have top:Computes axis (file∘Sigma.fst):=(copy axis).computes.first
  have i:N axis (fun z=>z.2.val):=(copy axis).computes.second
  have z:Computes axis (fun z:Axis=>Records.serial (List.ofFn (fun j=>(z.1.s.tapes j).file))):=
    top.second.first.second.congr (fun _=>(records_words _).symm)
  let act:=fun (z:Axis) (j:Fin z.1.k)=>pair (cell (ofGlyph (z.1.a.write j))) (tally (z.1.a.move j).val)
  have v:Computes axis (fun z:Axis=>Records.serial (List.ofFn (act z))):=top.second.second.second.congr (fun _=>(records_words _).symm)
  exact (ClausePrefix.Raw.getFin (fun z:Axis=>fun j=>(z.1.s.tapes j).file) Sigma.snd z i).both
    (ClausePrefix.Raw.getFin act Sigma.snd v i)
theorem perform:Computes file (fun u=>(u.s.perform u.a).file):=by
  have ts:=Records.table file Apply.k (fun u i=>((u.s.perform u.a).tapes i).file) (copy file).computes.first
    (readAxis.then_ (Shift.update.reindex shift))
  apply ((copy file).computes.second.second.first.both ts).congr;intro u;rw [records_words];rfl
end Apply

namespace Tick
def next (x:Tick):Configuration x.p.D.q x.p.D.k:=x.action.elim x.s x.s.perform
theorem next_rep (x:Tick) (C:Config x.p.D.q x.p.D.k 2) (h:Represents C x.s):
    Represents (x.p.advance C x.choice) x.next:=by
  have r:=CircuitRace.Represents.next (x.p.select x.choice) h
  suffices e:x.s.next (x.p.select x.choice)=x.next by rw [←e];exact r
  change (Vector.ofFn (fun i=>x.p.row i x.choice))[(code x.s.query).val].elim x.s x.s.perform=x.next
  rw [Vector.getElem_ofFn];rfl
theorem live:Computes file (fun x=>[x.action.isSome]):=by
  have out:=selection.congr (other:=fun x=>pair [x.action.isSome] (x.action.elim [] actionWord))
    (fun x=>by change instruction x.action=pair [x.action.isSome] (x.action.elim [] actionWord);cases x.action <;>rfl)
  exact out.first
theorem advance:Computes file (fun x=>x.next.file):=by
  apply PermissionBridgeOrdinary.cases_file file _ (fun x:Tick=>x.action.isSome) live
  · let u:=fun x:{x:Tick//x.action.isSome=false}=>x.val
    apply (snapshot.reindex u).congr;intro x;change x.val.s.file=x.val.next.file
    have e:x.val.action=none:=Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp x.property)
    rw [next,e];rfl
  · let X:={x:Tick//x.action.isSome=true};let u:X→Tick:=Subtype.val
    let a:=fun x:X=>x.val.action.get x.property
    let v:=fun x:X=>(⟨x.val.p.D.q,x.val.p.D.k,x.val.s,a x⟩:Apply)
    have e (x:X):x.val.action=some (a x):=(Option.some_get _).symm
    have record:Computes (file∘u) (fun x:X=>pair [true] (actionWord (a x))):=by
      apply (selection.reindex u).congr;intro x;change instruction x.val.action=_;rw [e];rfl
    have req:Computes (file∘u) (Apply.file∘v):=(count_.reindex u).both ((snapshot.reindex u).both record.second)
    apply (req.then_ (Apply.perform.reindex v)).congr;intro x;change (x.val.s.perform (a x)).file=x.val.next.file;rw [next,e];rfl
theorem acceptBit:Computes file (fun x=>[x.s.regs x.p.D.accept]):=
  FilterRank.bit_ file (fun x=>x.p.D.q) (fun x=>x.s.regs) (fun x=>x.p.D.accept) snapshot.first (description.then_ ((Program.field 3).reindex Tick.p))
end Tick
end Paper7.WilliamsHierarchy
#print axioms Paper7.WilliamsHierarchy.Tick.advance
#print axioms Paper7.WilliamsHierarchy.Tick.next_rep

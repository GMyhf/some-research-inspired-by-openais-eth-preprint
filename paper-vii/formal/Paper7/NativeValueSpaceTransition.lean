import Paper7.NativeValueSpaceWindow

/-! Ordinary complete-table transition on a finite window, conditional
only on the actual oracle reply. Both tracks, heads, and registers are
written back. The boundary convention is immaterial on timed runs,
where no head reaches the outer boundary before its last step. -/
noncomputable section
namespace Paper7.NativeValueOracle.SpaceWindow
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation Relativized
open WordSimulation.MultiTape MainUniform Numbers
set_option maxHeartbeats 1100000
attribute [local irreducible] Prints Computes

def movePos (d:Fin 3) (p:BoundedSpace.Pos R):BoundedSpace.Pos R:=
  if d=0 then ⟨p.val-1,by have:=p.isLt;omega⟩ else if d=1 then p else
    if h:p.val+1<2*R+1 then ⟨p.val+1,h⟩ else p

def advance (M:Relativized.Machine q k) (r:Request q k):Window q k where
  radius:=r.2.radius
  registers:=(action M r).register
  heads i:=movePos ((action M r).move i) (r.2.heads i)
  tracks i b j:=if j=r.2.heads i then (action M r).write i b else r.2.tracks i b j

theorem vector {α:Type} (w:α→Files.Word) (n:ℕ) (f:α→Fin n→Bool) (one:∀i,Prints w (fun a=>[f a i])):
    Prints w (fun a=>List.ofFn (f a)):=by
  induction n with
  | zero=>simpa only [List.ofFn_zero] using constant w []
  | succ n ih=>simpa only [List.ofFn_succ] using (one 0).append (ih (fun a i=>f a i.succ) (fun i=>one i.succ))

theorem head_file (M:Relativized.Machine q k) (t:Fin k):Prints req (fun r=>tally ((advance M r).heads t).val):=by
  let s:=@req q k;let n:=fun r:Request q k=>(r.2.heads t).val
  have head:Numbers.N s n:=((copy s).second.then_ ((bank t).first.reindex Prod.snd)).computes
  have grand:Numbers.N s (fun r=>posCount r.2):=(copy s).second.computes.then_ (cells.reindex Prod.snd)
  have after_:=plus head (const s 1);have canStep:=Capped.totalize (lt_ after_ grand)
  have forward:=MaskFile.choose canStep (Capped.totalize after_) (Capped.totalize head)
  have stay:=MaskFile.choose (output M (fun a=>decide (a.move t=1))) (Capped.totalize head) forward
  apply (MaskFile.choose (output M (fun a=>decide (a.move t=0))) (Capped.totalize (minus head (const s 1))) stay).congr
  intro r;change _=tally (movePos _ _).val
  unfold movePos
  by_cases left:(action M r).move t=0
  · simp [left,n]
  by_cases fixed:(action M r).move t=1
  · simp [fixed,n]
  by_cases room:(r.2.heads t).val+1<2*r.2.radius+1 <;>simp [left,fixed,n,posCount,room]

abbrev CellAt (q k:ℕ):=(r:Request q k)×BoundedSpace.Pos r.2.radius
def cellSrc (p:CellAt q k):Files.Word:=pair (req p.1) (tally p.2.val)
theorem changed_bit (M:Relativized.Machine q k) (t:Fin k) (b:Fin 2):
    Prints cellSrc (fun p:CellAt q k=>[(advance M p.1).tracks t b p.2]):=by
  let s:=@cellSrc q k
  have body:Prints s (fun p:CellAt q k=>p.1.2.file):=(copy s).first.second
  let own:=fun p:CellAt q k=>p.1.2
  have head:=body.then_ ((bank t).first.reindex own)
  have index_:Prints s (fun p:CellAt q k=>tally p.2.val):=(copy s).second
  have was:=ProbeRow.bitAt s (fun p:CellAt q k=>posCount p.1.2) (fun p=>p.1.2.tracks t b) Sigma.snd
    (body.then_ ((track t b).reindex own)) index_
  have now:Prints s (fun p:CellAt q k=>[(action M p.1).write t b]):=(copy s).first.then_ ((output M (fun a=>a.write t b)).reindex Sigma.fst)
  apply (MaskFile.choose (Capped.totalize (equals index_.computes head.computes)) now was).congr
  intro p;change (if decide (p.2.val=(p.1.2.heads t).val) then _ else _)=_
  by_cases eq:p.2=p.1.2.heads t
  · simp only [eq,decide_true,if_true,advance]
  · have ne:p.2.val≠(p.1.2.heads t).val:=fun h=>eq (Fin.ext h)
    simp only [ne,eq,decide_false,Bool.false_eq_true,if_false,advance]

theorem rebuilt (M:Relativized.Machine q k):Prints req (Window.file∘advance M):=by
  let s:=@req q k
  have count:Prints s (fun r=>tally (posCount r.2)):=(copy s).second.then_ ((Capped.totalize cells).reindex Prod.snd)
  have row (t:Fin k) (b:Fin 2):Prints s (fun r=>List.ofFn ((advance M r).tracks t b)):=by
    apply (ChoiceGrid.collect s (fun r=>posCount r.2) (fun r j=>[(advance M r).tracks t b j]) count (changed_bit M t b)).congr
    intro r;rw [←List.map_eq_flatMap];exact (List.ofFn_eq_map ..).symm
  have all_ (t:Fin k):Prints s (fun r=>(advance M r).bank t):=(head_file M t).both ((row t 0).both (row t 1))
  exact (copy s).second.first.both ((vector s q (fun r=>(action M r).register) (fun i=>output M (fun a=>a.register i))).both
    (CircuitRace.words_write s (fun r=>(advance M r).bank) all_))

end Paper7.NativeValueOracle.SpaceWindow
#print axioms Paper7.NativeValueOracle.SpaceWindow.rebuilt

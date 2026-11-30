import Paper7.RegionDemandRegionalStack
/-! A frame can emit an ordinary stack event or return the escape word
and receive a charged bit-RAM response. Every ordinary frame retains its
actual multitape execution and all the original length and space bounds. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.RamFrames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines

structure Port where
  accepts:Word→Word→Prop
  charge:Word→Word→ℕ
  area:Word→Word→ℕ

def Step (p:Port) (R:Routine) (W:ℕ) (q:Word) (e:Event) (t:ℕ):Prop:=
  R.takes q e.code t W ∨ ∃y u,e=.complete y ∧ R.takes q [] u W ∧
    p.accepts q y ∧ p.area q y≤W ∧ t=u+p.charge q y

def time (p:Port) (R:Routine) (W:ℕ) (q:Word) (e:Event):ℕ:=by
  classical
  exact if h:∃t,Step p R W q e t then Nat.find h else 0

theorem time_le (p:Port) {R:Routine} {W t:ℕ} {q:Word} {e:Event} (h:Step p R W q e t):
    time p R W q e≤t:=by
  classical
  rw [time,dif_pos ⟨t,h⟩];exact Nat.find_min' _ h

theorem realized (p:Port) {R:Routine} {W:ℕ} {q:Word} {e:Event} (h:∃t,Step p R W q e t):
    Step p R W q e (time p R W q e):=by
  classical
  rw [time,dif_pos h];exact Nat.find_spec h

def Legal (p:Port) (R:Routine) (M W:ℕ) (q:Word) (e:Event):Prop:=
  q.length≤M ∧ e.code.length≤M ∧ ∃t,Step p R W q e t

def bill (p:Port) (R:Routine) (W:ℕ) {L:Word→Event→Prop} {q y:Word}:Evaluation L q y→ℕ
  | .returned (q:=s) (y:=v) _=>1+time p R W s (.complete v)
  | .advanced (q:=s) (next:=v) _ tail=>1+time p R W s (.advance v)+bill p R W tail
  | .descended (q:=s) (child:=c) (parent:=a) _ child rest=>
    1+time p R W s (.descend c a)+bill p R W child+bill p R W rest

def One (p:Port) (R:Routine) (M W K:ℕ) (q:Word) (e:Event):Prop:=
  Legal p R M W q e ∧ 1+time p R W q e≤K
def Run (p:Port) (R:Routine) (M W K depth:ℕ) (q out:Word):Prop:=
  ∃ev:Evaluation (Legal p R M W) q out,bill p R W ev≤K ∧ ev.depth≤depth

theorem One.of_return (p:Port) {R:Routine} {M W t:ℕ} {q:Word} {e:Event} (src:q.length≤M) (dst:e.code.length≤M)
    (go:R.takes q e.code t W):One p R M W (1+t) q e:=
  ⟨⟨src,dst,t,Or.inl go⟩,Nat.add_le_add_left (time_le p (Or.inl go)) 1⟩

theorem One.read (p:Port) {R:Routine} {M W u:ℕ} {q y:Word} (src:q.length≤M) (dst:(Event.complete y).code.length≤M)
    (escape:R.takes q [] u W) (ans:p.accepts q y) (room:p.area q y≤W):
    One p R M W (1+(u+p.charge q y)) q (.complete y):=by
  have one:Step p R W q (.complete y) (u+p.charge q y):=Or.inr ⟨y,u,rfl,escape,ans,room,rfl⟩
  exact ⟨⟨src,dst,_,one⟩,Nat.add_le_add_left (time_le p one) 1⟩

theorem One.weaken (p:Port) {R:Routine} {M W K K':ℕ} {q:Word} {e:Event} (h:One p R M W K q e) (le:K≤K'):
    One p R M W K' q e:=⟨h.1,h.2.trans le⟩
theorem Run.weaken (p:Port) {R:Routine} {M W K K' b b':ℕ} {q y:Word} (h:Run p R M W K b q y) (t:K≤K') (s:b≤b'):
    Run p R M W K' b' q y:=by obtain ⟨e,et,es⟩:=h;exact ⟨e,et.trans t,es.trans s⟩

theorem done (p:Port) {R:Routine} {M W K:ℕ} {q y:Word} (h:One p R M W K q (.complete y)):
    Run p R M W K 0 q y:=⟨.returned h.1,h.2,le_rfl⟩
theorem advance (p:Port) {R:Routine} {M W K T d:ℕ} {q n y:Word} (h:One p R M W K q (.advance n))
    (tail:Run p R M W T d n y):Run p R M W (K+T) d q y:=by
  obtain ⟨a,at_,ad⟩:=tail;exact ⟨.advanced h.1 a,Nat.add_le_add h.2 at_,ad⟩
theorem descend (p:Port) {R:Routine} {M W K T c V d:ℕ} {q s a u y:Word} (h:One p R M W K q (.descend s a))
    (child:Run p R M W T c s u) (tail:Run p R M W V d (StackFile.resume a u) y):
    Run p R M W (K+T+V) (max (c+1) d) q y:=by
  obtain ⟨r,rt,rd⟩:=child;obtain ⟨b,bt,bd⟩:=tail
  exact ⟨.descended h.1 r b,Nat.add_le_add (Nat.add_le_add h.2 rt) bt,max_le_max (Nat.add_le_add_right rd _) bd⟩

inductive Macro (p:Port) (R:Routine) (i M W K H:ℕ) (x:Word):Event→Prop
  | step (e:Event) (acted:∀q,D1Frames.Located i x q→One p R M W K q (D1Frames.lift i e)):Macro p R i M W K H x e
  | local_ (y:Word) (acted:∀q,D1Frames.Located i x q→Run p R M W K H q y):Macro p R i M W K H x (.complete y)

end Paper7.RegionHierarchy.Deployment.Demand.RamFrames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.RamFrames.descend

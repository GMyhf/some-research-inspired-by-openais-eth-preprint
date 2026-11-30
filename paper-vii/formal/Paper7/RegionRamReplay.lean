import Paper7.RegionRamDeterminism
/-! Compare a uniform calculation with its execution on a completed
predecessor bank. Determinism transfers every actual read, the depth, and
the tighter uniform per-event clock, even when the second execution was
initially established without uniform bounds. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.RamFrames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines

structure Restriction (small large:Port):Prop where
  valid:∀q y,small.accepts q y→large.accepts q y
  tariff:small.charge=large.charge
  room:small.area=large.area

theorem Restriction.project {s p:Port} (sub:Restriction s p) {R:Routine} {W t:ℕ} {q:Word} {e:Event}:
    Step s R W q e t→Step p R W q e t:=by
  rintro (ordinary|⟨y,u,rfl,acted,reply,space_,clock⟩)
  · exact Or.inl ordinary
  · exact Or.inr ⟨y,u,rfl,acted,sub.valid q y reply,sub.room ▸ space_,sub.tariff ▸ clock⟩

theorem Restriction.same {s p:Port} (sub:Restriction s p) (unique:Unambiguous p)
    {R:Routine} {M W S V:ℕ} {q:Word} {e f:Event} (a:Legal p R M W q e) (b:Legal s R S V q f):e=f:=by
  obtain ⟨_,ha⟩:=a.2.2;obtain ⟨_,hb⟩:=b.2.2;exact output_step unique ha (sub.project hb)

theorem Restriction.replay {s p:Port} (sub:Restriction s p) {R:Routine} {M W S V:ℕ} {q:Word} {e:Event}
    (a:Legal p R M W q e) (b:Legal s R S V q e):
    Legal s R M W q e ∧ time s R W q e≤time p R W q e:=by
  let t:=time p R W q e
  have fast:Step p R W q e t:=realized p a.2.2
  have hold:Step s R W q e t:=by
    rcases fast with native|⟨y,u,rfl,mark,_,room,price⟩
    · exact Or.inl native
    · obtain ⟨_,slow⟩:=b.2.2
      rcases slow with normal|⟨v,_,eq,_,accepts,_,_⟩
      · exact False.elim (no_escape _ (output_unique normal mark))
      · cases eq;exact Or.inr ⟨_,_,rfl,mark,accepts,sub.room.symm ▸ room,sub.tariff.symm ▸ price⟩
  exact ⟨⟨a.1,a.2.1,t,hold⟩,time_le s hold⟩

theorem Restriction.trace {s p:Port} (sub:Restriction s p) (unique:Unambiguous p)
    {R:Routine} {M W S V:ℕ} {q y z:Word} (a:Evaluation (Legal p R M W) q y)
    (b:Evaluation (Legal s R S V) q z):
    y=z ∧ ∃c:Evaluation (Legal s R M W) q y,bill s R W c≤bill p R W a ∧ c.depth≤a.depth:=by
  induction a generalizing z with
  | @returned q y ha=>
    cases b with
    | returned hb=>
      have id:=sub.same unique ha hb
      cases id
      obtain ⟨step,paid⟩:=sub.replay ha hb
      exact ⟨rfl,.returned step,Nat.add_le_add_left paid 1,le_rfl⟩
    | advanced hb _=>cases sub.same unique ha hb
    | descended hb _ _=>cases sub.same unique ha hb
  | @advanced q nxt y ha rest ih=>
    cases b with
    | returned hb=>cases sub.same unique ha hb
    | advanced hb tail=>
      cases sub.same unique ha hb
      obtain ⟨id,tr,tt,td⟩:=ih tail
      obtain ⟨step,paid⟩:=sub.replay ha hb
      exact ⟨id,.advanced step tr,Nat.add_le_add (Nat.add_le_add_left paid 1) tt,td⟩
    | descended hb _ _=>cases sub.same unique ha hb
  | @descended q child parent arg y ha left right il ir=>
    cases b with
    | returned hb=>cases sub.same unique ha hb
    | advanced hb _=>cases sub.same unique ha hb
    | descended hb l r=>
      cases sub.same unique ha hb
      obtain ⟨eq,lc,lt,ld⟩:=il l
      cases eq
      obtain ⟨id,rc,rt,rd⟩:=ir r
      obtain ⟨step,paid⟩:=sub.replay ha hb
      exact ⟨id,.descended step lc rc,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left paid 1) lt) rt,
        max_le_max (Nat.add_le_add_right ld 1) rd⟩

theorem Restriction.run {s p:Port} (sub:Restriction s p) (unique:Unambiguous p)
    {R:Routine} {M W K d S V H b:ℕ} {q y:Word} (fast:Run p R M W K d q y) (ready:Run s R S V H b q y):
    Run s R M W K d q y:=by
  obtain ⟨a,at_,ad⟩:=fast;obtain ⟨v,_,_⟩:=ready
  obtain ⟨_,c,ct,cd⟩:=sub.trace unique a v;exact ⟨c,ct.trans at_,cd.trans ad⟩

end Paper7.RegionHierarchy.Deployment.Demand.RamFrames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.RamFrames.Restriction.run

import Paper7.NativeDfsExtensionArchiveBudget
/-! The raw file includes its complete low-coefficient modulus and the
original unprepared graph. All attainable original and derived local
registers have one polynomial bound in this raw length. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsActive.Storage
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
structure Past (C c A a B b:ℕ) where
  x:Stop
  legal:Legal x.geo
  logged:Logged C c A a B b x
private theorem asBound {α:Type} {N B:α→ℕ} (h:Storage.Small N B):∃C k:ℕ,∀r,B r≤C*(N r+1)^k:=h
attribute [local irreducible] Storage.Small Input.result NativeDfsActive.Placed.reduceAt NativeDfsOrigin.Table.Problem.output
set_option maxHeartbeats 750000

abbrev Past.N (r:Past C c A a B b):=r.x.input.source.length
theorem Past.budget (C c A a B b:ℕ):∃H j:ℕ,∀r:Past C c A a B b,
    r.x.frame.file.length+r.x.frame.job.source.length+r.x.file.length+r.x.input.profile.e≤H*(r.N+1)^j:=by
  let N:=@Past.N C c A a B b
  let graph:=fun r:Past C c A a B b=>r.x.geo.h.g
  have root:Small N (fun r=>(graph r).source.length):=(Small.same N).of_le (fun r=>(root_components r.x.input).1)
  have deg:Small N (fun r=>r.x.input.profile.e):=(Small.same N).of_le (fun r=>(root_components r.x.input).2)
  have mod_:Small N (fun r=>r.x.input.profile.bytes.length):=by simpa only [BinaryProfile.bytes,List.length_ofFn,Fintype.card_fin,Profile.e] using deg
  obtain ⟨U,u,prior⟩:=Storage.source_limit C c A a
  have old:Small N (fun r=>r.x.geo.r.source.length):=by
    apply (root.polynomial U u).of_le
    intro r
    have h:=prior r.x.geo r.legal r.logged.geometry
    exact (Nat.le_add_right r.x.geo.r.source.length r.x.geo.r.leaf.source.length).trans
      ((Nat.le_add_right _ r.x.geo.file.length).trans h)
  have act:Small N (fun r=>r.x.input.board C c):=
    ((root.polynomial (1000+Rate.front C c) 4)).add deg
  have first_:Small N (fun r=>(graph r).archive.length):=by
    apply ((((Small.const _ 38).mul root).add (Small.const _ 2)).mul (((Small.const _ 3).mul root).add (Small.const _ 2))).of_le
    exact fun r=>Storage.archive_root (graph r)
  have depth:Small N (fun r=>r.x.n.depth):=by
    apply ((Small.const _ 38).mul root).of_le;intro r;have h:=r.legal.bounds.charge;have q:=vertex_budget (graph r);change _≤38*(graph r).source.length at q;change _≤38*(graph r).source.length;exact (Nat.le_add_right ..).trans (h.trans q)
  have bank:Small N (fun r=>(r.x.input.book r.x.n r.x.geo.hist).length):=
    (first_.add (depth.mul (act.polynomial B b))).of_le (fun r=>r.logged.archive)
  have inside:Small N (fun r=>r.x.frame.rooted.source.length):=(old.add bank).of_le (fun r=>rebooked_size r.x.geo.r _)
  have frame:Small N (fun r=>r.x.frame.file.length):=mod_.pair inside
  have leaf:Small N (fun r=>r.x.frame.job.source.length):=frame.written (Frame.leaf.reindex (fun r:Past C c A a B b=>r.x.frame))
  have raw:Small N (fun r=>r.x.n.p):=frame.measured ((Frame.row 6).reindex (fun r:Past C c A a B b=>r.x.frame))
  have out:Small N (fun r=>r.x.file.length):=by
    change Small N (fun r=>(data r.x.input.profile.toProfile (r.x.input.result r.x.n r.x.geo.hist)).length)
    simpa only [bit_length] using deg.mul raw
  exact asBound (((frame.add leaf).add out).add deg)
end Paper7.NativeDfsExtension

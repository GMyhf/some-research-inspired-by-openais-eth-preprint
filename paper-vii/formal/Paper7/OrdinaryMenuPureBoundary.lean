import Paper7.OrdinaryMenuPurePackets
/-! Each clean, nonempty monochromatic packet exposes a different boundary
row at a nonzero shift. On the fixed all-one marker vector its only possible
odd local coefficient has no real column, including at negative shifts. -/
noncomputable section
namespace Paper7.OrdinaryMenuPure
open NativeNetwork NativePackets NativeTiles NativeCauchy ModeLabels OrdinaryMenuMarkers
open scoped Classical BigOperators
variable {R:Type} [CommRing R] {n a B d r:ℕ} {N:Net R}
abbrev ones (n:ℕ):Fin n→Bool:=fun _=>true
variable (F:Packing (host N (ones n)) a B) (O:Ownership F d r) (s:Symbols B r) (lab:Printed O.tiles s)
variable (t:FinitePrecision.Word (a+1)) (g:Fin r)
def missing (p:Fin B) (i:Fin (F.P.rows p)):Prop:=
  ∀j:Fin (F.P.cols p),node (origin a) t≠((F.P.colSlot p j).val:ℤ)-(F.P.rowSlot p i).val
theorem extreme (p:Fin B) (non:Nonempty (Fin (F.P.rows p))) (nz:node (origin a) t≠0):
    ∃i:Fin (F.P.rows p),missing F t p i:=by
  let rows:=Finset.univ.image (F.P.rowSlot p)
  have ne:rows.Nonempty:=⟨_,Finset.mem_image.mpr ⟨non.some,Finset.mem_univ _,rfl⟩⟩
  have col (j:Fin (F.P.cols p)):F.P.colSlot p j∈rows:=by
    obtain ⟨i,rfl⟩:=(F.M.mate p).surjective j
    rw [F.M.identifies];exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  by_cases positive:0<node (origin a) t
  · obtain ⟨i,_,hi⟩:=Finset.mem_image.mp (Finset.max'_mem rows ne)
    refine ⟨i,fun j eq_=>?_⟩
    have cmp:=Finset.le_max' rows (F.P.colSlot p j) (col j)
    have v:(F.P.colSlot p j).val≤(F.P.rowSlot p i).val:=hi ▸ cmp
    omega
  · obtain ⟨i,_,hi⟩:=Finset.mem_image.mp (Finset.min'_mem rows ne)
    refine ⟨i,fun j eq_=>?_⟩
    have cmp:=Finset.min'_le rows (F.P.colSlot p j) (col j)
    have v:(F.P.rowSlot p i).val≤(F.P.colSlot p j).val:=hi ▸ cmp
    omega

include lab in
theorem forced_boundary (nz:node (origin a) t≠0) (p:↥(clean F s g)):
    ∃i:Fin (O.tiles.rows p.val g),bad N (ones n) F O t g ⟨p.val,i⟩:=by
  have spec:=Finset.mem_filter.mp p.property
  have real_:= (Finset.mem_filter.mp spec.1).2
  obtain ⟨i,hi⟩:=extreme F t p.val real_.2 nz
  obtain ⟨⟨u,j⟩,hu⟩:=(O.tiles.rowAt p.val).surjective i
  subst i
  have uu:u=g:=(lab.row p.val u j).trans (real_.1 _)
  subst u
  have marker:∃e:Fin n,wire F p.val (O.tiles.rowAt p.val ⟨g,j⟩)=.inr e:=by
    cases e:wire F p.val (O.tiles.rowAt p.val ⟨g,j⟩) with
    | inr k=>exact ⟨k,rfl⟩
    | inl k=>
      have eq_:packOf F (.inl k)=p.val:=by rw [←e];unfold packOf wire;rw [Equiv.symm_apply_apply]
      exact False.elim (spec.2 ⟨k,eq_⟩)
  obtain ⟨e,eq_⟩:=marker
  refine ⟨j,⟨e,eq_,rfl⟩,?_⟩
  intro w match_;exact False.elim (hi (O.tiles.colAt p.val ⟨g,w.1,w.2⟩) match_)

include lab in
theorem distinct (nz:node (origin a) t≠0):
    (clean F s g).card≤(Finset.univ.filter (bad N (ones n) F O t g)).card:=by
  let pick (p:↥(clean F s g)):Position O.tiles g:=⟨p.val,Classical.choose (forced_boundary F O s lab t g nz p)⟩
  have take (p:↥(clean F s g)):bad N (ones n) F O t g (pick p):=Classical.choose_spec (forced_boundary F O s lab t g nz p)
  let all_:=Finset.univ.filter (bad N (ones n) F O t g)
  let f (p:↥(clean F s g)):↥all_:=⟨pick p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,take p⟩⟩
  have inj:Function.Injective f:=fun _ _ eq_=>Subtype.ext (congrArg (fun x:↥all_=>x.val.1) eq_)
  have le_:=Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_coe] using le_
end Paper7.OrdinaryMenuPure
#print axioms Paper7.OrdinaryMenuPure.forced_boundary
#print axioms Paper7.OrdinaryMenuPure.distinct

import Paper7.FourCloneMomentTenMenu

/-! Index every acquired completed register by a genuine pin order and a
printed probe. The physical source group is recovered from the input
packing, including when other groups have empty tiles. -/
noncomputable section
namespace Paper7.FourCloneMoment.OriginalFile
open CNF Label PaperRing FinitePrecision NativeNetwork NativePackets ModeLabels Locations
open scoped Classical BigOperators
variable {V K:Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (G:Finset (V×V)) (key:V→K) (regular:∀v,GraphCutMoments.degree G v=3)
variable {N E X:ℕ} (vertex:V≃Fin N) (edge:G≃Fin E) (external:K≃Fin X)
variable (σ:V→Bool) (large:4≤PermissionSchedule.appendixDepth (inputSize G))
abbrev Us_:=Us G key regular vertex edge external
abbrev Seats_ (t:Us_ G key regular vertex edge external):=Fin (pinSet G key regular vertex edge external σ t).card
abbrev origin_ (t:Us_ G key regular vertex edge external) (b:Seats_ G key regular vertex edge external σ t):Fin (precision G):=
  getOrder G regular σ (form G key regular vertex edge external σ) (chart_ G key regular vertex edge external σ)
    (Nat.zero_lt_succ _) (read_limit G (width_ G regular large)) t b
abbrev Request:=((t:Us_ G key regular vertex edge external)×(Seats_ G key regular vertex edge external σ t)×Fin (TenMenu.points G))
omit [Fintype K] in
theorem register_count:Fintype.card (Request G key regular vertex edge external σ)=Fintype.card V*TenMenu.points G:=by
  rw [Fintype.card_sigma];simp only [Fintype.card_prod,Fintype.card_fin]
  rw [←Finset.sum_mul];apply congrArg (·*_)
  exact Nat.add_right_cancel (Locations.count G regular σ (form G key regular vertex edge external σ) (chart_ G key regular vertex edge external σ))
omit [Fintype K] in
theorem pin_location (t:Us_ G key regular vertex edge external) (b:Seats_ G key regular vertex edge external σ t):
    let O:=chart_ G key regular vertex edge external σ
    let s:=tag_ G key regular vertex edge external
    src s t.1 t.2.2≠dst s t.1 t.2.2 ∧ 0<O.tiles.cols t.1 (src s t.1 t.2.2) t.2.2 ∧ b.val+1≤2^(k G+1):=by
  let F:=form G key regular vertex edge external σ;let O:=chart_ G key regular vertex edge external σ
  let s:=tag_ G key regular vertex edge external
  let j:=sortedSeats G regular σ F O t b
  obtain ⟨v,here⟩:∃v,allPorts G regular σ F O ⟨t,j.val⟩=pinWire G v:=(Finset.mem_filter.mp j.property).2
  have pos:pinPos G regular σ F O v=⟨t,j.val⟩:=(congrArg (allPorts G regular σ F O).symm here).symm.trans (Equiv.symm_apply_apply _ _)
  have place:tileOf G regular σ F O v=t:=congrArg Sigma.fst pos
  have apart:=pin_crosses (R:=field G) G key regular σ (ids G vertex edge) (tape G key regular vertex edge external) v
  change src s (tileOf G regular σ F O v).1 (tileOf G regular σ F O v).2.2≠dst s (tileOf G regular σ F O v).1 (tileOf G regular σ F O v).2.2 at apart
  rw [place] at apart
  have owner:=printed_owner G regular σ F O s (paperPrint G key regular vertex edge external σ) v
  rw [place] at owner
  have n:0<O.tiles.cols t.1 t.2.1 t.2.2:=Nat.zero_lt_of_lt j.val.isLt
  dsimp only
  exact ⟨apart,owner ▸ n,b.isLt.trans_le (positions_bound G regular σ F O (Nat.zero_lt_succ _) t)⟩
omit [Fintype K] in
theorem address_legal (t:Us_ G key regular vertex edge external) (b:Seats_ G key regular vertex edge external σ t):
    let s:=tag_ G key regular vertex edge external
    let ord:=origin_ G key regular vertex edge external σ large t b
    ∃v:NativeDfsBudget.Original.Screened s 0 (precision G) (M G),NativeDfsBudget.Original.address s v.val=Mode.singleton s t.1 t.2.2 ord:=by
  let shape:=TenMenu.available G regular large
  have pos:0<M G:=by have h:=shape.1;unfold TenMenu.budget at h;omega
  exact (Mode.legal _ _ _ _ (pin_location G key regular vertex edge external σ t b).1 _ pos).1
end Paper7.FourCloneMoment.OriginalFile
#print axioms Paper7.FourCloneMoment.OriginalFile.register_count
#print axioms Paper7.FourCloneMoment.OriginalFile.address_legal

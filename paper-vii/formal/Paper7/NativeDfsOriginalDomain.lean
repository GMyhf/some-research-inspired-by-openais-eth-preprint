import Paper7.NativeDfsHistoryOriginal
/-! The root invariant follows from the original parameters. The degree
is the largest incidence multiplicity over both sides of the actual
graph; parallel edges count separately and isolated vertices contribute
zero. The jet length is independent of the root precision. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

noncomputable def peak {n h:ℕ} (f:Fin n→Fin h):ℕ:=Finset.univ.sup (fun v=>Fintype.card {i:Fin n//f i=v})
noncomputable def maximum (g:OriginalGraph):ℕ:=max (peak g.x) (peak g.y)

theorem peak_le {n h:ℕ} (f:Fin n→Fin h):peak f≤n:=by
  classical
  apply Finset.sup_le;intro v _
  have cast:=Fintype.card_le_of_injective (fun i:{i:Fin n//f i=v}=>i.val) Subtype.val_injective
  simpa only [Fintype.card_fin] using cast

theorem lower {n h:ℕ} (f:Fin n→Fin h) (v:Fin h):Fintype.card {i:Fin n//f i=v}≤peak f:=
  Finset.le_sup (f:=fun t=>Fintype.card {i:Fin n//f i=t}) (Finset.mem_univ v)

theorem original_bounds (g:OriginalGraph) (edges:0<g.E) (scale:g.s=g.E)
    (degree:g.delta=maximum g) (p:0<g.p) (ell:0<g.ell):RootBounds g 1:=by
  classical
  let i:Fin g.E:=⟨0,edges⟩
  have exists_:Nonempty {j:Fin g.E//g.x j=g.x i}:=⟨⟨i,rfl⟩⟩
  have pos:0<maximum g:=(Fintype.card_pos_iff.mpr exists_).trans_le ((lower g.x (g.x i)).trans (Nat.le_max_left ..))
  have size:maximum g≤g.E:=max_le (peak_le g.x) (peak_le g.y)
  have top:g.delta≤NativePhysicalSlots.Packing.degree g.s g.delta:=Nat.le_max_left ..
  have all_:maximum g≤NativePhysicalSlots.Packing.degree g.s g.delta:=degree.ge.trans top
  refine ⟨degree ▸ pos,?_,p,ell,?_,?_,?_⟩
  · rw [degree,scale];exact size
  · rw [scale,Nat.one_mul]
  · intro v;exact (lower g.x v).trans ((Nat.le_max_left _ (peak g.y)).trans all_)
  · intro v;exact (lower g.y v).trans ((Nat.le_max_right (peak g.x) _).trans all_)

theorem original_maximum (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∀(h:Direct.Problem) (T W:ℕ),
    0<h.g.E→h.g.s=h.g.E→h.g.delta=maximum h.g→0<h.g.p→0<h.g.ell→h.valid D d T W→
    ∃t w,FileCall.Returns Z o (Fields.word h.source) (Fields.word h.answer) t w:=by
  obtain ⟨Z,o,go⟩:=original D d 1
  exact ⟨Z,o,fun h T W e s d p l valid=>go h T W (original_bounds h.g e s d p l) valid⟩

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.original_maximum

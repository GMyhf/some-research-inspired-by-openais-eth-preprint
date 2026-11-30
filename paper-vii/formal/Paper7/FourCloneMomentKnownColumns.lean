import Paper7.FourCloneMomentTileRead

/-! The subtracted quantities require no hidden sign. Ordinary
columns can be evaluated on the all-false input. Every unary column
has known total mass one. Its only port would belong to the
queried pin list, so it never enters a background numerator. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open NativePackets NativeNetwork ModeLabels Locations
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] (σ:V→Bool) {a B r:ℕ} (F:Packing (network G regular R σ) a B) (O:Ownership F 0 r)
def unaryId:Column G→Option V
  | .inr (.inl v)=>some v
  | _=>none
theorem nonpin_table (u:Column G) (known:unaryId G u=none) (x:Wire G→Bool):
    colAccept G regular σ u x=colAccept G regular (fun _=>false) u x:=by
  rcases u with v|u
  · rfl
  · rcases u with v|u
    · cases known
    · cases u <;>rfl
def offWeight (g:Fin r) (v:OldColumns.Old F O g) (x:OldColumns.Port v.val→Bool):ℕ:=
  (colAccept G regular (fun _=>false) v.val (OldColumns.extend (N:=network G regular R σ) v.val x)).toNat*
    ∏e:OldColumns.Port v.val,if selectedCol G regular σ F O g v e ∧ x e=true then 1+(Kernel.binomial a).natAbs else 1
def graphMass (g:Fin r) (v:OldColumns.Old F O g):ℕ:=
  if (unaryId G v.val).isSome then 1 else Columns.mass (offWeight G regular σ F O g) v
theorem graph_mass (g:Fin r) (v:OldColumns.Old F O g) (miss:∀x,¬Routing.last_ F (pinWire G x)):
    Columns.mass (natWeight G regular σ F O g) v=graphMass G regular σ F O g v:=by
  by_cases free:unaryId G v.val=none
  · unfold graphMass;rw [free];change (∑x,natWeight G regular σ F O g v x)=∑x,offWeight G regular σ F O g v x
    apply Finset.sum_congr rfl;intro x _;unfold natWeight offWeight;rw [nonpin_table G regular σ _ free]
  · obtain ⟨u,gu⟩:=v
    rcases u with u|u
    · exact False.elim (free rfl)
    · rcases u with u|u
      · subst g;exact (pin_moments G regular σ F O u (miss u)).1
      · exact False.elim (free (by cases u <;>rfl))
theorem graph_base (g:Fin r) (miss:∀x,¬Routing.last_ F (pinWire G x)):
    baseNat G regular σ F O g=∏v,graphMass G regular σ F O g v:=
  Finset.prod_congr rfl (fun v _=>graph_mass G regular σ F O g v miss)
def graphMark (t:TileKey B r) (j:Fin (cells G regular σ F O t)):ℕ:=
  let z:=atPort G regular σ F O t.1 t.2.1 t.2.2 j
  Columns.numerator (offWeight G regular σ F O t.2.1) z.1 (fun bits=>(bits z.2).toNat)*
    ∏v∈Finset.univ.erase z.1,graphMass G regular σ F O t.2.1 v
theorem background_mark (t:TileKey B r) (j:Fin (cells G regular σ F O t)) (other:j∉positions G regular σ F O t)
    (miss:∀v,¬Routing.last_ F (pinWire G v)):
    localMark G regular σ F O t j=graphMark G regular σ F O t j:=by
  let z:=atPort G regular σ F O t.1 t.2.1 t.2.2 j
  have public_:unaryId G z.1.val=none:=by
    by_contra! none
    have entered (v:V) (pin:z.1.val=pinCol G v):False:=by
      have h:z.2.val=pinWire G v:=by
        let e:OldColumns.Port (N:=network G regular R σ) (pinCol G v):=⟨z.2.val,z.2.property.trans pin⟩
        exact congrArg Subtype.val (only_pin G regular σ v e)
      exact other (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,h⟩)
    generalize hc:z.1.val=u at none
    rcases u with u|u
    · exact none rfl
    · rcases u with u|u
      · exact entered u hc
      · exact none (by cases u <;>rfl)
  change Columns.numerator _ z.1 _*_ = Columns.numerator _ z.1 _*_
  apply congrArg₂ (·*·)
  · apply Finset.sum_congr rfl;intro bits _;unfold natWeight offWeight;rw [nonpin_table G regular σ _ public_]
  · exact Finset.prod_congr rfl (fun v _=>graph_mass G regular σ F O t.2.1 v miss)
def known (t:TileKey B r) (b:ℕ):ℤ:=∑j∈Finset.univ\positions G regular σ F O t,
  (O.tiles.indices t.1 t.2.1 t.2.2 j:ℤ)^b*(graphMark G regular σ F O t j:ℤ)
theorem background_known (t:TileKey B r) (b:ℕ) (miss:∀v,¬Routing.last_ F (pinWire G v)):
    background G regular σ F O t b=known G regular σ F O t b:=by
  apply Finset.sum_congr rfl;intro j hj
  rw [background_mark G regular σ F O t j (Finset.mem_sdiff.mp hj).2 miss]
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.graph_base
#print axioms Paper7.FourCloneMoment.CNF.background_known

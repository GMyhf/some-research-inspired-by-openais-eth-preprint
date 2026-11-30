import Paper7.FourCloneMomentNatural

/-! A unary pin column contains exactly its one original incident
wire, and its local nonnegative table is the literal delta at the
unknown sign. An unshifted pin therefore has partition sum one and
one-bit moment equal to that sign in the unreduced integers. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open NativePackets NativeTiles NativeNetwork PermissionUniversalVertex
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] (σ:V→Bool) {a B d r:ℕ}
    (F:Packing (network G regular R σ) a B) (O:Ownership F d r)
abbrev pinCol (v:V):Column G:=Sum.inr (Sum.inl v)
def pinAt (v:V):OldColumns.Port (N:=network G regular R σ) (pinCol G v):=⟨pinWire G v,rfl⟩
theorem only_pin (v:V) (e:OldColumns.Port (N:=network G regular R σ) (pinCol G v)):
    e=pinAt G regular σ v:=by
  rcases e with ⟨⟨p,b⟩,he⟩
  cases b
  · cases he
  · rcases p with j|p
    · have w:j=v:=Sum.inl.inj (Sum.inr.inj he);subst j;rfl
    · rcases p with p|p <;>cases he
def pinChoices (v:V):Bool≃(OldColumns.Port (N:=network G regular R σ) (pinCol G v)→Bool) where
  toFun b _:=b
  invFun x:=x (pinAt G regular σ v)
  left_inv _:=rfl
  right_inv x:=funext (fun e=>congrArg x (only_pin G regular σ v e).symm)
theorem selected_last (g:Fin r) (v:OldColumns.Old F O g) (e:OldColumns.Port v.val) (hit:selectedCol G regular σ F O g v e):
    Routing.last_ F e.val:=by
  let q:=(OldColumns.map_ F O g).symm ⟨v,e⟩
  have wire:=congrArg (fun u:PersistedPorts.ColFiber F O g=>u.2.val) ((OldColumns.map_ F O g).apply_symm_apply ⟨v,e⟩)
  change F.colWire ⟨q.1,O.tiles.colAt q.1 ⟨g,q.2.1,q.2.2⟩⟩=e.val at wire
  obtain ⟨i,real_⟩:=hit
  unfold Routing.last_;rw [←wire,Equiv.symm_apply_apply]
  exact (Routing.ends F q.1 _ _ real_).2
def placedPin (v:V):OldColumns.Old F O (O.cg (pinCol G v)):=⟨pinCol G v,rfl⟩
theorem unary_nat (v:V) (miss:¬Routing.last_ F (pinWire G v)) (b:Bool):
    natWeight G regular σ F O _ (placedPin G regular σ F O v) (pinChoices G regular σ v b)=
      if b=σ v then 1 else 0:=by
  let g:=O.cg (pinCol G v);let node:=placedPin G regular σ F O v
  unfold natWeight
  have none_ (e:OldColumns.Port (N:=network G regular R σ) (pinCol G v)):¬selectedCol G regular σ F O g node e:=by
    intro h;apply miss;rw [only_pin G regular σ v e] at h;exact selected_last G regular σ F O g node _ h
  change (colAccept G regular σ (pinCol G v) _).toNat*(∏e:OldColumns.Port (N:=network G regular R σ) (pinCol G v),
    if selectedCol G regular σ F O g node e ∧ _ then 1+(Kernel.binomial a).natAbs else 1)=_
  simp only [none_,false_and,if_false,Finset.prod_const_one,mul_one]
  change (decide (OldColumns.extend (N:=network G regular R σ) (pinCol G v) (pinChoices G regular σ v b) (pinWire G v)=σ v)).toNat=_
  unfold OldColumns.extend;rw [dif_pos (show (network G regular R σ).right (pinWire G v)=pinCol G v from rfl)]
  change (decide (b=σ v)).toNat=_
  by_cases eq_:b=σ v <;>simp [eq_]
theorem pin_moments (v:V) (miss:¬Routing.last_ F (pinWire G v)):
    let w:=natWeight G regular σ F O (O.cg (pinCol G v))
    let u:=placedPin G regular σ F O v
    Columns.mass w u=1 ∧ Columns.numerator w u (fun x=>(x (pinAt G regular σ v)).toNat)=(σ v).toNat:=by
  dsimp only
  constructor
  · apply ((pinChoices G regular σ v).sum_comp (natWeight G regular σ F O _ (placedPin G regular σ F O v))).symm.trans
    change (∑b:Bool,natWeight G regular σ F O (O.cg (pinCol G v)) (placedPin G regular σ F O v) (pinChoices G regular σ v b))=1
    simp_rw [unary_nat G regular σ F O v miss];simp
  · apply ((pinChoices G regular σ v).sum_comp (fun x=>natWeight G regular σ F O _ (placedPin G regular σ F O v) x*(x (pinAt G regular σ v)).toNat)).symm.trans
    change (∑b:Bool,natWeight G regular σ F O (O.cg (pinCol G v)) (placedPin G regular σ F O v) (pinChoices G regular σ v b)*b.toNat)=(σ v).toNat
    simp_rw [unary_nat G regular σ F O v miss];cases σ v <;> simp
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.pin_moments

import Paper7.FinitePrecisionExposedOrdinary

/-! A routed ordinary hard core contributes its original count to one
zero-mode child. Every remaining child contributes exactly one, for
every polarity of every auxiliary unary component. -/

namespace Paper7.ExposedOrdinary

open FinitePrecision NativeCauchy NativePackets NativeTiles NativeNetwork SourceHost MarkerHost
  SubdivisionSpin ModeLabels ZeroMode Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {R E V U:Type} [CommRing R] [Fintype E] [Fintype V] [Fintype U]
  (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R) (pol:U→Bool)
  {a B d r n:ℕ} (F:Packing (network own T pol) a B) (O:Ownership F d r)
  (s:Symbols B r) (small:d<a) (t:Word (a+1)) (lab:Printed O.tiles s) (ac:Active d t)
  (P:Plan own T pol F O t)

noncomputable def coding (g:Fin r) : ((Hard own T pol F O t P g→Bool)×(Pin own T pol F O g→Bool)) ≃ (Owned F O g→Bool) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans ((columns own T pol F O s small t lab ac P g).arrowCongr (Equiv.refl _))

theorem coded {g:Fin r} (u:Hard own T pol F O t P g ⊕ Pin own T pol F O g)
    (x:Hard own T pol F O t P g→Bool) (y:Pin own T pol F O g→Bool) :
    coding own T pol F O s small t lab ac P g (x,y) (columns own T pol F O s small t lab ac P g u)=Sum.elim x y u := by
  change Sum.elim x y ((columns own T pol F O s small t lab ac P g).symm (columns own T pol F O s small t lab ac P g u))=_
  rw [Equiv.symm_apply_apply]

noncomputable def hardFactor (g:Fin r) (x:Hard own T pol F O t P g→Bool) : R :=
  ∏v:Old own T pol F O g,T v.val (fun e=>x ⟨e.val.1,(P.hardOwner v.val).symm.trans v.property⟩)

theorem retained {g:Fin r} (h:Hard own T pol F O t P g→Bool) (k:Pin own T pol F O g→Bool) :
    retainedRow F O g (route O.tiles t g (assign F O (binary own T pol)
      (fun u=>coding own T pol F O s small t lab ac P g (h,k) u.1)))=
    hardFactor own T pol F O t P g h*∏u:Pin own T pol F O g,if k u=pol u.val then 1 else 0 := by
  classical
  let x:=coding own T pol F O s small t lab ac P g (h,k)
  let y:=rowEmbed F O g (route O.tiles t g (assign F O (binary own T pol) (fun u=>x u.1)))
  have hard (v:Old own T pol F O g) (e:{e:E×Bool // own e=v.val}) :
      y (Sum.inl e.val)=h ⟨e.val.1,(P.hardOwner v.val).symm.trans v.property⟩ := by
    have hg:O.rg ((network own T pol).left (Sum.inl e.val))=g:=by
      change O.rg (Sum.inl (own e.val))=g;rw [e.property];exact v.property
    have hit:=physical_spin F O (binary own T pol) s small t lab ac (P.hardRead e.val.1 e.val.2) hg x
    exact hit.trans (coded own T pol F O s small t lab ac P (.inl ⟨e.val.1,(P.hardOwner v.val).symm.trans v.property⟩) h k)
  have pin (u:Pin own T pol F O g) : y (Sum.inr (u.val,true))=k u := by
    have hit:=physical_spin F O (binary own T pol) s small t lab ac (P.pinRead u.val) u.property x
    exact hit.trans (coded own T pol F O s small t lab ac P (.inr u) h k)
  change (∏v:{v:(network own T pol).V // O.rg v=g},(network own T pol).lval v.val y)=_
  rw [←(rows own T pol F O g).prod_comp,Fintype.prod_sum_type,Fintype.prod_sum_type]
  change (∏v:Old own T pol F O g,T v.val (fun e=>y (Sum.inl e.val)))*
    ((∏_u:Free own T pol F O g,(1:R))*∏u:Pin own T pol F O g,if y (Sum.inr (u.val,true))=pol u.val then 1 else 0)=_
  simp only [prod_const_one,one_mul,pin,hardFactor]
  congr 1
  apply prod_congr rfl;intro v _
  exact congrArg (T v.val) (funext (hard v))

set_option maxHeartbeats 1200000 in
include lab ac in
theorem sum_hard (z:R) (matrix:Routing (weights F.P t z) t) (g:Fin r) :
    contraction (SelectedRecurrence.childNet s small t z F O (empty s d n) g)=
      ∑x:Hard own T pol F O t P g→Bool,hardFactor own T pol F O t P g x := by
  classical
  rw [zero_spin F O (binary own T pol) s small t z lab matrix,
    ←(coding own T pol F O s small t lab ac P g).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl;intro h _
  simp_rw [retained own T pol F O s small t lab ac P h]
  rw [sum_eq_single (fun u:Pin own T pol F O g=>pol u.val)]
  · simp
  · intro k _ ne
    obtain ⟨u,no⟩:∃u:Pin own T pol F O g,k u≠pol u.val:=Classical.not_forall.mp fun hs=>ne (funext hs)
    have fail : (∏u:Pin own T pol F O g,if k u=pol u.val then (1:R) else 0)=0:=prod_eq_zero (mem_univ u) (if_neg no)
    rw [fail,mul_zero]
  · simp

noncomputable def coreEdge : E ≃ Hard own T pol F O t P P.core where
  toFun e:=⟨e,rfl⟩
  invFun:=Subtype.val
  left_inv _:=rfl
  right_inv _:=rfl

noncomputable def coreRow : V ≃ Old own T pol F O P.core where
  toFun v:=⟨v,P.hardOwner v⟩
  invFun:=Subtype.val
  left_inv _:=rfl
  right_inv _:=rfl

set_option maxHeartbeats 1000000 in
include lab ac in
theorem exposed (z:R) (matrix:Routing (weights F.P t z) t) (g:Fin r) :
    contraction (SelectedRecurrence.childNet s small t z F O (empty s d n) g)=
      if g=P.core then contraction (subdivide own T) else 1 := by
  classical
  rw [sum_hard own T pol F O s small t lab ac P z matrix]
  by_cases he:g=P.core
  · subst g;rw [if_pos rfl]
    have orig:=original own T pol
    rw [network,disjoint_value,signed_value,mul_one] at orig
    rw [orig,←((coreEdge own T pol F O t P).arrowCongr (Equiv.refl Bool)).sum_comp]
    apply sum_congr rfl;intro x _
    rw [hardFactor,←(coreRow own T pol F O t P).prod_comp]
    rfl
  · rw [if_neg he]
    letI : IsEmpty (Hard own T pol F O t P g):=⟨fun e=>he e.property.symm⟩
    letI : IsEmpty (Old own T pol F O g):=⟨fun v=>he (v.property.symm.trans (P.hardOwner v.val))⟩
    simp [hardFactor]

#print axioms sum_hard
#print axioms exposed

end Paper7.ExposedOrdinary

import Paper7.AlgebraPermissionUniversalVertex
import Paper7.FinitePrecisionExposedOrdinary

/-! Summing the two choices at an actual free or pinned ordinary row.
At arbitrary old tensors the retained local transforms reassemble to
the shared-column contraction of the original hard graph. -/
namespace Paper7.PermissionUniversalLocal
open Finset NativeNetwork ExposedOrdinary PermissionUniversalSoft PermissionUniversalVertex
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {E V U R:Type} [Fintype E] [Fintype V] [Fintype U] [CommRing R]
variable (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R) (pol:U→Bool)

abbrev OP (v:V):={e:E×Bool // own e=v}
noncomputable def localOld (c:R) (x:E→Bool) (v:V):R:=
  ∑b:OP own v→Bool,T v b*∏e:OP own v,kernel c (b e) (x e.val.1)

def oldPort (v:V):OP own v ≃ Edge (N:=network own T pol) (.inl v) where
  toFun e:=⟨.inl e.val,congrArg Sum.inl e.property⟩
  invFun q:=match q with
    | ⟨.inl e,h⟩=>⟨e,Sum.inl.inj h⟩
    | ⟨.inr _,h⟩=>nomatch h
  left_inv _:=rfl
  right_inv q:=by rcases q with ⟨e|e,h⟩;rfl;contradiction

def unaryPort (u:U) (s:Bool):Edge (N:=network own T pol) (.inr (u,s)):=⟨.inr (u,s),rfl⟩

theorem only (u:U) (s:Bool) (q:Edge (N:=network own T pol) (.inr (u,s))):q=unaryPort own T pol u s:=by
  rcases q with ⟨v|v,h⟩;contradiction
  exact Subtype.ext (congrArg Sum.inr (Sum.inr.inj h))

def unaryBits (u:U) (s:Bool):Bool ≃ (Edge (N:=network own T pol) (.inr (u,s))→Bool) where
  toFun b _:=b
  invFun z:=z (unaryPort own T pol u s)
  left_inv _:=rfl
  right_inv z:=funext (fun q=>congrArg z (only own T pol u s q).symm)

theorem unary (u:U) (s:Bool) (c:R) (read:Edge (N:=network own T pol) (.inr (u,s))→Bool):
    table (N:=network own T pol) (.inr (u,s)) c read=if s then kernel c (pol u) (read (unaryPort own T pol u s)) else 1:=by
  classical
  rw [table,←(unaryBits own T pol u s).sum_comp]
  have factor (b:Bool):(∏e:Edge (N:=network own T pol) (.inr (u,s)),kernel c (unaryBits own T pol u s b e) (read e))=
      kernel c b (read (unaryPort own T pol u s)):=by
    rw [prod_eq_single (unaryPort own T pol u s)]
    · rfl
    · intro j _ ne;exact (ne (only own T pol u s j)).elim
    · simp
  simp_rw [factor];rw [Fintype.sum_bool]
  change ((if s then (if (extend (N:=network own T pol) (.inr (u,s)) (unaryBits own T pol u s true) (Sum.inr (u,s)))=pol u then (1:R) else 0) else 1)*_+(if s then (if (extend (N:=network own T pol) (.inr (u,s)) (unaryBits own T pol u s false) (Sum.inr (u,s)))=pol u then (1:R) else 0) else 1)*_)=_
  simp only [extend,dif_pos (show (network own T pol).left (.inr (u,s))=.inr (u,s) from rfl)]
  cases s <;> cases pol u <;> cases read (unaryPort own T pol u _) <;> simp [kernel,unaryBits]

theorem old (v:V) (c:R) (x:E→Bool) (read:Edge (N:=network own T pol) (.inl v)→Bool)
    (ports:∀e:OP own v,read (oldPort own T pol v e)=x e.val.1):
    table (N:=network own T pol) (.inl v) c read=localOld own T c x v:=by
  classical
  let q:=oldPort own T pol v
  let h:=q.arrowCongr (Equiv.refl Bool)
  rw [table,←h.sum_comp,localOld];apply sum_congr rfl;intro z _
  congr 1
  · change T v (fun e=>extend (N:=network own T pol) (.inl v) (h z) (.inl e.val))=T v z
    apply congrArg;funext e
    change (if he:(network own T pol).left (.inl e.val)=.inl v then h z ⟨.inl e.val,he⟩ else false)=_
    rw [dif_pos (show (network own T pol).left (Sum.inl e.val)=Sum.inl v from congrArg Sum.inl e.property)]
    change z (q.symm (q e))=z e;rw [Equiv.symm_apply_apply]
  · rw [←q.prod_comp];apply prod_congr rfl;intro e _
    change kernel c (z (q.symm (q e))) (read (q e))=_
    rw [Equiv.symm_apply_apply,ports]

def byVertex:((E×Bool)→Bool)≃((v:V)→OP own v→Bool) where
  toFun z _ e:=z e.val
  invFun z e:=z (own e) ⟨e,rfl⟩
  left_inv _:=rfl
  right_inv z:=by funext v e;rcases e with ⟨e,rfl⟩;rfl

noncomputable def weights (z:E×Bool→Bool):R:=∏v,T v (fun e=>z e.val)

theorem all_rows (c:R) (x:E→Bool):
    (∏v,localOld own T c x v)=∑z:E×Bool→Bool,weights own T z*
      ∏e:E,kernel c (z (e,false)) (x e)*kernel c (z (e,true)) (x e):=by
  classical
  unfold localOld;rw [Fintype.prod_sum,←(byVertex own).sum_comp]
  apply sum_congr rfl;intro z _;rw [prod_mul_distrib];congr 1
  let f (q:(v:V)×OP own v):R:=kernel c (z q.2.val) (x q.2.val.1)
  change (∏v:V,∏e:OP own v,f ⟨v,e⟩)=_
  rw [←Fintype.prod_sigma,←(Equiv.sigmaFiberEquiv own).symm.prod_comp f,Fintype.prod_prod_type]
  apply prod_congr rfl;intro u _;rw [Fintype.prod_bool];exact mul_comm _ _

theorem assemble (c:R):(∑x:E→Bool,∏v,localOld own T c x v)=soft (weights own T) (edge c):=by
  simp_rw [all_rows];rw [sum_comm,←shared]
  exact sum_congr rfl (fun z _=>by rw [mul_sum])

#print axioms unary
#print axioms old
#print axioms assemble
end Paper7.PermissionUniversalLocal

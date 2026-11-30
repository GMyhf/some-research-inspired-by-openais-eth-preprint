import Paper7.AlgebraPermissionCoreOrbit
import Paper7.AlgebraPermissionPathRelabel
import Paper7.RootedWalk

/-! The trusted endpoint count is also the number of ordinary vertex
orders starting at s, ending at t, and passing just the consecutive arcs. -/
namespace Paper7.PermissionEndpointOrders
open CycleCompletion Equiv HamiltonianClock PermissionPathRelabel
open scoped Classical

variable {X:Type} [Fintype X] {n:ℕ} (G:X→X→Prop) (s t:X) (size:Fintype.card X=n+1)

abbrev Orders (G:X→X→Prop) (s t:X) (n:ℕ):=
  {e:Fin (n+1)≃X // e 0=s ∧ e (Fin.last n)=t ∧ ∀i:Fin n,G (e i.castSucc) (e i.succ)}

noncomputable def positions (p:Spanning X):Fin (n+1)≃X:=
  (finCongr size.symm).trans (orbit p.val s p.property)

theorem zero (p:Spanning X):positions s size p 0=s:=rfl

theorem successor (p:Spanning X)(i:Fin n):positions s size p i.succ=p.val (positions s size p i.castSucc):=by
  change (p.val^(i.val+1)) s=p.val ((p.val ^ i.val) s)
  rw [pow_succ',Equiv.Perm.mul_apply]

theorem last (p:Endpoints G s t):positions s size p.val (Fin.last n)=t:=by
  have ends:=PermissionCoreOrbit.last p.val s t p.property.1
  have idx:position p.val.val s p.val.property t=n:=by omega
  change (p.val.val^n) s=t
  rw [←idx,orbit_position]

noncomputable def asOrder (p:Endpoints G s t):Orders G s t n :=
  ⟨positions s size p.val,zero s size p.val,last G s t size p,fun i=>by
    rw [successor]
    apply p.property.2
    intro eq
    exact Fin.castSucc_ne_last i ((positions s size p.val).injective (eq.trans (last G s t size p).symm))⟩

private theorem rotate (j:Fin n):finRotate (n+1) j.castSucc=j.succ:=finRotate_of_lt j.isLt

noncomputable def asPath (e:Orders G s t n):Endpoints G s t:=by
  let f:=e.val.permCongr (finRotate (n+1))
  have at_(i:Fin (n+1)):f (e.val i)=e.val (finRotate (n+1) i):=by simp [f]
  refine ⟨⟨f,relabel e.val (RootedWalk.rotation_spans (n+1))⟩,?_,?_⟩
  · exact (congrArg f e.property.2.1.symm).trans ((at_ _).trans ((congrArg e.val (finRotate_last (n:=n))).trans e.property.1))
  · intro x hx
    obtain ⟨i,rfl⟩:=e.val.surjective x
    induction i using Fin.lastCases with
    | last=>exact (hx e.property.2.1).elim
    | cast j=>rw [at_,rotate j];exact e.property.2.2 j

noncomputable def equiv : Orders G s t n≃Endpoints G s t where
  toFun:=asPath G s t
  invFun:=asOrder G s t size
  left_inv e:=by
    apply Subtype.ext;apply Equiv.ext;intro i
    change positions s size (asPath G s t e).val i=e.val i
    induction i using Fin.induction with
    | zero=>exact (zero s size _).trans e.property.1.symm
    | succ j ih=>
      rw [successor,ih]
      change e.val.permCongr (finRotate (n+1)) (e.val j.castSucc)=e.val j.succ
      simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply,rotate j]
  right_inv p:=by
    apply Subtype.ext;apply Subtype.ext;apply Equiv.ext;intro x
    let e:=positions s size p.val
    obtain ⟨i,rfl⟩:=e.surjective x
    change e.permCongr (finRotate (n+1)) (e i)=p.val.val (e i)
    simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply]
    induction i using Fin.lastCases with
    | last=>rw [finRotate_last];exact (zero s size _).trans (p.property.1.symm.trans (congrArg p.val.val (last G s t size p).symm))
    | cast j=>rw [rotate j];exact successor s size _ j

#print axioms equiv
end Paper7.PermissionEndpointOrders

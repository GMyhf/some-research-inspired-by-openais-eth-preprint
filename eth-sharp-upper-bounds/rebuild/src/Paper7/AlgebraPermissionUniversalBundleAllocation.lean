import Paper7.FinitePrecisionExposingCapacity
import Paper7.AlgebraPermissionUniversalAux
import Paper7.AlgebraPermissionUniversalStrandOwners

/-! The original collision construction now labels one right vertex for
each bundle. Distinct physical columns keep independent spins even
when their full public words agree. -/
namespace Paper7.PermissionUniversalBundleAllocation
open SourceSeats SourceFilling ExposureSeats Finset
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {E V B A:Type} [Fintype E] [Fintype V] [Fintype B] [DecidableEq E] [DecidableEq V] [DecidableEq B]
  {k r b:ℕ} [Inhabited (Fin r)] (own:E×Bool→V) (bundle:E→B) (g h:Fin r)

omit [DecidableEq E] in
theorem allocate (Δ:ℕ) (hl:∀v,Fintype.card {e:E×Bool // own e=v}≤Δ)
    (hr:∀u,Fintype.card {e:E×Bool // bundle e.1=u}≤Δ)
    (density:(Fintype.card (E×Bool):ℚ)/Fintype.card (MainLayout.Label (Fin k) (Fin r))≤(b*4*2^(k+2):ℕ)/8)
    (variance:(2:ℚ)*Fintype.card (E×Bool)*Δ≤(((b*4*2^(k+2):ℕ):ℚ)/8)^2):
    ∃l:V→Word (k+2) r,∃c:B→Word (k+2) r,∃slots:E×Bool↪Segment k r b,
      (∀v,l v 0=g) ∧ (∀u,c u 0=g) ∧ (∀v,l v 1=h) ∧ (∀u,c u 1=h) ∧
      (∀e,Core (cell (seat (slots e) 0))) ∧ ∀e,cell (seat (slots e) 0)=(l (own e),c (bundle e.1)):=by
  classical
  obtain ⟨l,c,coll⟩:=SourceLabels.choose_labels (T:=Fin k) (A:=Fin r) own (fun e=>bundle e.1) Δ hl hr
  let f:=originalClass own (prepend g h ∘ l) (prepend g h ∘ c ∘ bundle)
  have room (z):Fintype.card (Fibre f z)≤b*4*2^k:=by
    have side:=shortened own g h l (c∘bundle) z
    have bound:=load_quarter (coll (strip z.1) (strip z.2)) density variance
    change 4*SourceHost.oldLoad own l (c∘bundle) (strip z.1) (strip z.2)≤b*4*2^(k+2) at bound
    rw [pow_add,show 2^2=4 by decide,←Nat.mul_assoc] at bound
    change Fintype.card (Fibre (originalClass own (prepend g h ∘ l) (prepend g h ∘ (c∘bundle))) z)≤_
    omega
  refine ⟨prepend g h ∘ l,prepend g h ∘ c,reserve f room,fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl,?_,reserved_cell f room⟩
  intro e;rw [reserved_cell];exact fixed_core g h _ _

def bundlePos {n:ℕ} (q:(E×PermissionUniversalAux.Inc n)×Bool):E:=q.1.1

theorem degree {n:ℕ} (e:E):Fintype.card {q:(E×PermissionUniversalAux.Inc n)×Bool // bundlePos q=e}=2*(2*n+1):=by
  let eq:{q:(E×PermissionUniversalAux.Inc n)×Bool // bundlePos q=e}≃(PermissionUniversalAux.Inc n×Bool):={
    toFun:=fun q=>(q.val.1.2,q.val.2)
    invFun:=fun q=>⟨((e,q.1),q.2),rfl⟩
    left_inv:=by rintro ⟨⟨⟨u,i⟩,s⟩,h⟩;change u=e at h;subst u;rfl
    right_inv:=by rintro ⟨j,s⟩;rfl }
  rw [Fintype.card_congr eq];simp [PermissionUniversalAux.Inc,Fintype.card_prod];ring

#print axioms allocate
#print axioms degree
end Paper7.PermissionUniversalBundleAllocation

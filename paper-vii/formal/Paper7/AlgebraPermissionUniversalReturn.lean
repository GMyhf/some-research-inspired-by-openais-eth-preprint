import Paper7.AlgebraPermissionUniversalLayout
import Paper7.AlgebraPermissionUniversalMatrix
import Paper7.AlgebraPermissionUniversalLocal
import Paper7.AlgebraPermissionUniversalExtra
import Paper7.FinitePrecisionOnlyZero

/-! Actual right-endpoint group child and full probe on the completed
ordinary packet array. Only the selected column of each original
edge persists. Every other physical subdivision in the group gives
one independently summed bit. -/
namespace Paper7.PermissionUniversalReturn
open Finset NativeNetwork NativePackets NativeTiles NativeCauchy ModeLabels SubdivisionSpin ZeroMode
  SourceSeats ExposedOrdinary MeshRatio PermissionUniversalRight PermissionUniversalVertex
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {E V R:Type} [Fintype E] [Fintype V] [CommRing R] {k r b n:ℕ} (γ:Word (k+2) r) (copies:E×Bool ↪ Copies b)
variable (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R)

local notation "layout₀" => PermissionUniversalLayout.packing γ copies own T
local notation "owners₀" => PermissionUniversalLayout.groups γ copies own T
local notation "net₀" => PermissionUniversalLayout.Netw γ copies own T
local notation "P" => (fun _:PermissionUniversalSeats.Units γ copies=>false)
local notation "g₀" => γ 0
local notation "t" => last (k+2+1)
local notation "c" => (coeff (k+2):R)
local notation "D" => binary own T P
local notation "S" => (symbols (b:=b) (r:=r) (0:Fin (k+2)))
theorem positive (k:ℕ):0<k+2:=by omega
local notation "ha" => positive k

noncomputable def privateCol:E ↪ Owned layout₀ owners₀ g₀:=
  ⟨fun e=>⟨.inr (.inl e),PermissionUniversalLayout.special_owner γ copies own T e⟩,
  fun _ _ h=>Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h))⟩

noncomputable def spin {g:Fin r} (x:Owned layout₀ owners₀ g→Bool):(net₀).E→Bool:=
  rowEmbed layout₀ owners₀ g (route (owners₀).tiles t g (assign layout₀ owners₀ D (fun q=>x q.1)))
noncomputable def term {g:Fin r} (x:Owned layout₀ owners₀ g→Bool) (v:Vert layout₀ owners₀ g):R:=
  table (N:=net₀) v.val c (fun e=>spin γ copies own T x e.val)

theorem pad {g:Fin r} (x:Owned layout₀ owners₀ g→Bool) (u:PermissionUniversalSeats.Units γ copies) (s:Bool) (hg:(owners₀).rg (.inr (u,s))=g):
    term γ copies own T x ⟨.inr (u,s),hg⟩=1:=by
  unfold term;rw [PermissionUniversalLocal.unary own T P]
  cases s
  · rfl
  · change PermissionUniversalSoft.kernel c false (spin γ copies own T x (.inr (u,true)))=1
    rw [spin,PermissionUniversalLayout.pin_misses γ copies own T u g hg];simp [PermissionUniversalSoft.kernel]

theorem hard {v:V} (x:Owned layout₀ owners₀ g₀→Bool):
    term γ copies own T x ⟨.inl v,rfl⟩=PermissionUniversalLocal.localOld own T c (fun e=>x (privateCol γ copies own T e)) v:=by
  unfold term;apply PermissionUniversalLocal.old
  rintro ⟨⟨e,s⟩,he⟩
  exact physical_spin layout₀ owners₀ D S ha t (printed 0) (active ha) (PermissionUniversalLayout.hard_read γ copies own T e s) rfl x

theorem at_core (x:Owned layout₀ owners₀ g₀→Bool):
    (∏v:Vert layout₀ owners₀ g₀,term γ copies own T x v)=∏v:V,PermissionUniversalLocal.localOld own T c
      (fun e=>x (privateCol γ copies own T e)) v:=by
  let ins:V↪Vert layout₀ owners₀ g₀:=⟨fun v=>⟨.inl v,rfl⟩,fun _ _ h=>Sum.inl.inj (congrArg Subtype.val h)⟩
  calc
    _=∏v:V,term γ copies own T x (ins v):=PermissionUniversalExtra.ones ins _ (by
      rintro ⟨v|⟨u,s⟩,h⟩ no
      · exact (no ⟨v,rfl⟩).elim
      · exact pad γ copies own T x u s h)
    _=_:=prod_congr rfl (fun v _=>hard γ copies own T (v:=v) x)

theorem off_core {g:Fin r} (ng:g≠g₀) (x:Owned layout₀ owners₀ g→Bool):(∏v:Vert layout₀ owners₀ g,term γ copies own T x v)=1:=by
  apply prod_eq_one;rintro ⟨v|⟨u,s⟩,hv⟩ _
  · exact (ng hv.symm).elim
  · exact pad γ copies own T x u s hv

noncomputable def exponent (g:Fin r):ℕ:=Fintype.card (Owned layout₀ owners₀ g)-(if g=g₀ then Fintype.card E else 0)

noncomputable abbrev value (g:Fin r):R:=
  contraction (SelectedRecurrence.childNet S ha t 0 layout₀ owners₀ (empty S 0 n) g)

variable (φ:TruncatedProbeMenu.Base→+*R)
include φ

set_option maxHeartbeats 1200000 in
theorem child (g:Fin r):value (n:=n) γ copies own T g=(2:R)^exponent γ copies own T g*
    (if g=g₀ then PermissionUniversalSoft.soft (PermissionUniversalLocal.weights own T) (PermissionUniversalSoft.edge c) else 1):=by
  classical
  unfold value
  have real:=PermissionUniversalVertex.physical (n:=n) layout₀ owners₀ D S ha t 0 c (PermissionUniversalMatrix.right φ (layout₀).P ha) (printed 0) g
  apply real.trans
  change (∑x:Owned layout₀ owners₀ g→Bool,∏v:Vert layout₀ owners₀ g,term γ copies own T x v)=_
  by_cases hg:g=g₀
  · subst g;simp only [at_core,exponent,↓reduceIte]
    rw [←PermissionUniversalLocal.assemble]
    refine Eq.trans ?_ (PermissionUniversalExtra.count (privateCol γ copies own T) (fun x=>∏v,PermissionUniversalLocal.localOld own T c x v))
    apply sum_congr
    · ext z;simp
    · intro z _;rfl
  · simp [off_core γ copies own T hg,exponent,hg]

theorem full (nil:(2:R)^(n+1)=0):
    deformation (layout₀).P (leftValue layout₀) (rightValue layout₀) (weights (layout₀).P t 0)=
      (2:R)^(∑g,exponent γ copies own T g)*PermissionUniversalSoft.soft (PermissionUniversalLocal.weights own T) (PermissionUniversalSoft.edge c):=by
  rw [ZeroMode.complete layout₀ owners₀ S ha t 0 φ nil (printed 0) (active ha) (MeshRatio.crossing_zero (owners₀).tiles S (printed 0) ha t (active ha))]
  change (∏g,value (n:=n) γ copies own T g)=_
  simp_rw [child γ copies own T φ];rw [prod_mul_distrib,←prod_pow_eq_pow_sum];simp

#print axioms child
#print axioms full
end Paper7.PermissionUniversalReturn

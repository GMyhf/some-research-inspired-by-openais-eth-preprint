import Paper7.AlgebraPermissionDiagonalChecks
import Paper7.AlgebraPermissionUniversalStrandRows

/-! Contract the actual old row table against one shared bridge spin
per selected segment and zero at every unselected old endpoint.
Negative padding rows are evaluated from the same physical reads. -/
namespace Paper7.PermissionDiagonalVertex
open NativeNetwork NativeTiles NativePackets SourceSeats ExposedOrdinary SubdivisionSpin MeshRatio ZeroMode
  PermissionUniversalVertex PermissionDiagonalLayout PermissionDiagonalChecks
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {A U E V R:Type} [Fintype A] [Fintype U] [Fintype E] [Fintype V] [CommRing R] {k r b:ℕ}
  (γ:Word (k+2) r) (ids:(A⊕U)×Bool↪Copies b) (align:(A⊕U)×Bool≃E×Bool)
  (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R)
local notation "NW" => Netw γ ids own T
local notation "L" => packing γ ids align own T
local notation "O" => groups γ ids align own T
local notation "S" => (symbols (b:=b) (r:=r) (0:Fin (k+2)))
local notation "D" => binary own T (fun _:PermissionDiagonalSeats.Units γ ids=>false)
local notation "t" => prev (k+2)
local notation "ha" => PermissionUniversalStrandOwners.pos k
local notation "g" => γ 0
local notation "J" => PermissionDiagonalChecks.split γ ids align own T
local notation "H" => second γ ids align own T
local notation "B" => FRow γ ids align own T (γ 0)
local notation "π" => perm γ ids align own T (γ 0)

def inputs (y:A→Bool) (v:E×Bool):Bool:=(align.symm v).1.elim y (fun _=>false)
noncomputable def spin (x:Owned L O g→Bool):(NW).E→Bool:=
  rowEmbed L O g (route (O).tiles t g (assign L O D (fun u=>x u.1)))
noncomputable def term (x:Owned L O g→Bool) (v:Vert L O g):R:=
  table (N:=NW) v.val (-1) (fun e=>spin γ ids align own T x e.val)

theorem old_ (x:Owned L O g→Bool) (v:V):term γ ids align own T x ⟨.inl v,rfl⟩=
    PermissionUniversalWarp.port own T (-1) (inputs align (fun a=>x (J (.inr (.inl a))))) v:=by
  apply PermissionUniversalWarp.port_value
  intro e
  change spin γ ids align own T x (.inl e.val)=_
  obtain ⟨⟨a|u,s⟩,he⟩:=align.surjective e.val
  · rw [←he,inputs,Equiv.symm_apply_apply]
    exact physical_spin L O D S ha t (printed 0) (PermissionUniversalStrandOwners.active _)
      (PermissionDiagonalReads.hard γ ids align own T a s) rfl x
  · rw [←he,inputs,Equiv.symm_apply_apply]
    exact PermissionDiagonalReads.inactive γ ids align own T u s _

theorem free (x:Owned L O g→Bool) (u:PermissionDiagonalSeats.Units γ ids) (hg:(O).rg (.inr (u,false))=g):
    term γ ids align own T x ⟨.inr (u,false),hg⟩=1:=by unfold term;rw [PermissionUniversalLocal.unary];rfl

theorem selected_pin (x:Owned L O g→Bool) (a:A):
    term γ ids align own T x ⟨.inr (.inl (.inl a),true),special_row ..⟩=1:=by
  unfold term;rw [PermissionUniversalLocal.unary]
  change PermissionUniversalSoft.kernel (-1:R) false (spin γ ids align own T x (.inr (.inl (.inl a),true)))=1
  unfold spin;rw [PermissionDiagonalReads.isolated];simp [PermissionUniversalSoft.kernel]

theorem final_pin (x:Owned L O g→Bool) (u:U):
    term γ ids align own T x ⟨.inr (.inl (.inr u),true),special_row ..⟩=
      PermissionUniversalFiller.test (x (J (.inr (.inr (H u))))):=by
  unfold term;rw [PermissionUniversalLocal.unary]
  change PermissionUniversalSoft.kernel (-1:R) false (spin γ ids align own T x (.inr (.inl (.inr u),true)))=_
  have hit:=physical_spin L O D S ha t (printed 0) (PermissionUniversalStrandOwners.active _)
    (PermissionDiagonalReads.extra γ ids align own T u) (special_row γ ids align own T (.inr u) true) x
  exact congrArg (PermissionUniversalSoft.kernel (-1:R) false) hit

theorem primary (x:Owned L O g→Bool) (f:B):
    term γ ids align own T x ⟨.inr (.inr f.val,true),f.property⟩=
      PermissionUniversalFiller.test (x (J (.inr (.inr (π f))))):=by
  unfold term;rw [PermissionUniversalLocal.unary]
  change PermissionUniversalSoft.kernel (-1:R) false (spin γ ids align own T x (.inr (.inr f.val,true)))=_
  have hit:=physical_spin L O D S ha t (printed 0) (PermissionUniversalStrandOwners.active _)
    (first γ ids align own T f.val) f.property x
  exact congrArg (PermissionUniversalSoft.kernel (-1:R) false) hit

#print axioms old_
#print axioms selected_pin
#print axioms final_pin
#print axioms primary
end Paper7.PermissionDiagonalVertex

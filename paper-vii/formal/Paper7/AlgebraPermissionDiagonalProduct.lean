import Paper7.AlgebraPermissionDiagonalVertex

/-! Product of the row tables in the source group, with each
physical final inspection and each primary inspection represented. -/
set_option maxHeartbeats 1400000
namespace Paper7.PermissionDiagonalProduct
open SourceSeats ExposureSeats ExposedOrdinary NativeNetwork NativeTiles NativePackets SubdivisionSpin MeshRatio
  PermissionUniversalVertex ZeroMode PermissionDiagonalLayout PermissionDiagonalChecks PermissionDiagonalVertex
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {A U E V R:Type} [Fintype A] [Fintype U] [Fintype E] [Fintype V] [CommRing R] {k r b:ℕ}
  (γ:Word (k+2) r) (ids:(A⊕U)×Bool↪Copies b) (align:(A⊕U)×Bool≃E×Bool)
  (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R)
local notation "L" => packing γ ids align own T
local notation "O" => groups γ ids align own T
local notation "g" => γ 0
local notation "B" => FRow γ ids align own T (γ 0)
local notation "F" => FCol γ ids align own T (γ 0)
local notation "J" => PermissionDiagonalChecks.split γ ids align own T
local notation "H" => second γ ids align own T
local notation "π" => perm γ ids align own T (γ 0)

def tag:V⊕(U⊕B)→V⊕(PermissionDiagonalSeats.Units γ ids×Bool)
  | .inl v=>.inl v
  | .inr (.inl u)=>.inr (.inl (.inr u),true)
  | .inr (.inr f)=>.inr (.inr f.val,true)

theorem unique:Function.Injective (tag γ ids align own T):=by
  rintro (v|u|f) (v'|u'|f') h <;> simp only [tag,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,and_true,reduceCtorEq] at h ⊢
  all_goals first | exact h | contradiction | exact Subtype.ext h

noncomputable def kept:V⊕(U⊕B)↪Vert L O g where
  toFun v:=⟨tag γ ids align own T v,by
    rcases v with v|u|f
    · rfl
    · exact special_row γ ids align own T (.inr u) true
    · exact f.property⟩
  inj':=fun _ _ h=>unique γ ids align own T (congrArg Subtype.val h)

theorem product (x:Owned L O g→Bool):
    (∏v:Vert L O g,term γ ids align own T x v)=
    (∏v:V,PermissionUniversalWarp.port own T (-1) (inputs align (fun a=>x (J (.inr (.inl a))))) v)*
      ((∏f:F,PermissionUniversalFiller.test (x (J (.inr (.inr f)))))*∏u:U,PermissionUniversalFiller.test (x (J (.inr (.inr (H u)))))):=by
  let ins:=kept γ ids align own T
  let term_:=term γ ids align own T x
  have h:(∏v,term_ v)=∏v,term_ (ins v):=PermissionUniversalExtra.ones ins term_ (by
    rintro ⟨v|⟨(a|u)|f,s⟩,ok⟩ outside
    · exact (outside ⟨.inl v,rfl⟩).elim
    · cases s
      · exact free γ ids align own T x _ ok
      · exact selected_pin γ ids align own T x a
    · cases s
      · exact free γ ids align own T x _ ok
      · exact (outside ⟨.inr (.inl u),rfl⟩).elim
    · cases s
      · exact free γ ids align own T x _ ok
      · exact (outside ⟨.inr (.inr ⟨f,ok⟩),rfl⟩).elim)
  change (∏v,term_ v)=_
  rw [h,Fintype.prod_sum_type,Fintype.prod_sum_type]
  have hv (v:V):term_ (ins (.inl v))=_:=old_ γ ids align own T x v
  have hu (u:U):term_ (ins (.inr (.inl u)))=_:=final_pin γ ids align own T x u
  have hf (f:B):term_ (ins (.inr (.inr f)))=_:=primary γ ids align own T x f
  simp_rw [hv,hu,hf]
  rw [←(π).prod_comp (fun f:F=>PermissionUniversalFiller.test (R:=R) (x (J (.inr (.inr f))))),mul_comm (∏u:U,_)]

#print axioms product
end Paper7.PermissionDiagonalProduct

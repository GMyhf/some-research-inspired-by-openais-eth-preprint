import Paper7.AlgebraPermissionDiagonalReads
import Paper7.AlgebraPermissionUniversalStrandOwners

/-! In each group every ordinary filler column is inspected exactly
once. The spare terminal pins inspect distinct final filler columns
a second time. Every inspection stays in its printed source group. -/
namespace Paper7.PermissionDiagonalChecks
open SourceSeats ExposureSeats ExposedOrdinary NativeNetwork NativeTiles NativePackets
  SubdivisionSpin MenuRows ZeroMode MeshRatio PermissionDiagonalSeats PermissionDiagonalLayout
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {A U E V R:Type} [Fintype A] [Fintype U] [Fintype E] [Fintype V] [CommRing R] {k r b:ℕ}
  (γ:Word (k+2) r) (ids:(A⊕U)×Bool↪Copies b) (align:(A⊕U)×Bool≃E×Bool)
  (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R)
local notation "P" => positions γ ids align
local notation "L" => packing γ ids align own T
local notation "O" => groups γ ids align own T
local notation "S" => (symbols (b:=b) (r:=r) (0:Fin (k+2)))
local notation "t" => prev (k+2)
local notation "ha" => PermissionUniversalStrandOwners.pos k
local notation "Vac" => PermissionUniversalSeats.Vac γ ids
abbrev Fill:=((A⊕U)×Bool)×Fin (2^(k+1)-1)⊕(Vac×(Slot k×Fin 2))
noncomputable def swap:Vac≃Vac:=⟨PermissionUniversalSeats.flip γ ids,PermissionUniversalSeats.flip γ ids,
  PermissionUniversalSeats.flip_flip γ ids,PermissionUniversalSeats.flip_flip γ ids⟩
noncomputable def rho:Fill γ ids≃Fill γ ids:=Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (swap γ ids) (Equiv.refl _))

theorem vacantRead (v:Vac) (j:Slot k) (i:Fin 2):
    Reads L t (.inr (.inr (.inr (v,j,i)),true)) (.inr (.inr (.inr (PermissionUniversalSeats.flip γ ids v,j,i)))):=by
  apply PermissionDiagonalReads.adjacent γ ids align own T _ (.inr (.inr (.inr (PermissionUniversalSeats.flip γ ids v,j,i)),false))
  · rw [PermissionDiagonalSlots.empty,PermissionDiagonalSlots.empty];rfl
  · rw [PermissionDiagonalSlots.empty,PermissionDiagonalSlots.empty]
    change 4*j.val+(2*i.val+1)=4*j.val+(2*i.val)+1;omega

theorem first (f:Fill γ ids):Reads L t (.inr (.inr f,true)) (.inr (.inr (rho γ ids f))):=by
  rcases f with ⟨v,j⟩|⟨v,j,i⟩
  · exact PermissionDiagonalReads.middle .. 
  · exact vacantRead .. 

theorem same (f:Fill γ ids):(O).cg (.inr (.inr (rho γ ids f)))=(O).rg (.inr (.inr f,true)):=
  reads_owner L O S ha t (printed 0) (PermissionUniversalStrandOwners.active _) (first γ ids align own T f)

variable (g:Fin r)
abbrev FRow:={f:Fill γ ids // (O).rg (.inr (.inr f,true))=g}
abbrev FCol:={f:Fill γ ids // (O).cg (.inr (.inr f))=g}
noncomputable def perm:FRow γ ids align own T g≃FCol γ ids align own T g where
  toFun f:=⟨rho γ ids f.val,(same γ ids align own T f.val).trans f.property⟩
  invFun f:=⟨(rho γ ids).symm f.val,by rw [←same,Equiv.apply_symm_apply];exact f.property⟩
  left_inv f:=Subtype.ext ((rho γ ids).symm_apply_apply f.val)
  right_inv f:=Subtype.ext ((rho γ ids).apply_symm_apply f.val)

noncomputable def second:U↪FCol γ ids align own T (γ 0) where
  toFun u:=⟨.inl ((.inr u,true),PermissionDiagonalReads.terminal k),
    (reads_owner L O S ha t (printed 0) (PermissionUniversalStrandOwners.active _)
      (PermissionDiagonalReads.extra γ ids align own T u)).trans (special_row ..)⟩
  inj' a b eq:=by
    have v:=congrArg Subtype.val eq
    change Sum.inl ((Sum.inr a,true),PermissionDiagonalReads.terminal k)=Sum.inl ((Sum.inr b,true),PermissionDiagonalReads.terminal k) at v
    exact Sum.inr.inj (congrArg Prod.fst (congrArg Prod.fst (Sum.inl.inj v)))

noncomputable def split:((E⊕U)⊕(A⊕FCol γ ids align own T (γ 0)))≃Owned L O (γ 0) where
  toFun x:=match x with
    | .inl (.inl e)=>⟨.inl e,rfl⟩
    | .inl (.inr u)=>⟨.inr (.inl (.inr u)),special_col ..⟩
    | .inr (.inl a)=>⟨.inr (.inl (.inl a)),special_col ..⟩
    | .inr (.inr f)=>⟨.inr (.inr f.val),f.property⟩
  invFun x:=match x with
    | ⟨.inl e,_⟩=>.inl (.inl e)
    | ⟨.inr (.inl (.inr u)),_⟩=>.inl (.inr u)
    | ⟨.inr (.inl (.inl a)),_⟩=>.inr (.inl a)
    | ⟨.inr (.inr f),ok⟩=>.inr (.inr ⟨f,ok⟩)
  left_inv x:=by rcases x with (e|u)|(a|f) <;> rfl
  right_inv x:=by rcases x with ⟨e|((a|u)|f),ok⟩ <;> rfl

#print axioms vacantRead
#print axioms perm
#print axioms second
#print axioms split
end Paper7.PermissionDiagonalChecks

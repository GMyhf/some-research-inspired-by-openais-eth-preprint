import Paper7.AlgebraPermissionUniversalLocal
import Paper7.FinitePrecisionExposedReturns

/-! At the physical exposed packing, sum over each real old tensor and
each already present signed pin at the matched numerical edge weight. -/
namespace Paper7.PermissionExposedSoftRows
open Finset NativeNetwork NativeCauchy NativePackets NativeTiles ModeLabels ExposedOrdinary
  SubdivisionSpin ZeroMode PermissionUniversalLocal PermissionUniversalVertex
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable
variable {R E V U:Type} [CommRing R] [Fintype E] [Fintype V] [Fintype U]
  (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R) (pol:U→Bool) {a B d r:ℕ}
  (F:Packing (network own T pol) a B) (O:Ownership F d r) (s:Symbols B r) (small:d<a)
  (t:FinitePrecision.Word (a+1)) (lab:Printed O.tiles s) (ac:Active d t) (P:Plan own T pol F O t) (g:Fin r)
local notation "D" => binary own T pol
local notation "H" => Hard own T pol F O t P g
local notation "Bₚ" => Pin own T pol F O g
local notation "X" => coding own T pol F O s small t lab ac P g

noncomputable def hard (c:R) (h:H→Bool):R:=∏v:Old own T pol F O g,
  localOld own T c (fun e=>h ⟨e,(P.hardOwner v.val).symm.trans v.property⟩) v.val

theorem rows_value (c:R) (h:H→Bool) (k:Bₚ→Bool):
    (∏v:Vert F O g,table (N:=network own T pol) v.val c (fun e=>rowEmbed F O g
      (route O.tiles t g (assign F O D (fun q=>X (h,k) q.1))) e.val))=
      hard own T pol F O t P g c h*∏u:Bₚ,PermissionUniversalSoft.kernel c (pol u.val) (k u):=by
  classical
  let x:=X (h,k)
  let y:=rowEmbed F O g (route O.tiles t g (assign F O D (fun q=>x q.1)))
  have hardRead (v:Old own T pol F O g) (e:OP own v.val):
      y (.inl e.val)=h ⟨e.val.1,(P.hardOwner v.val).symm.trans v.property⟩:=by
    have hg:O.rg ((network own T pol).left (.inl e.val))=g:=by
      change O.rg (.inl (own e.val))=g;rw [e.property];exact v.property
    exact (physical_spin F O D s small t lab ac (P.hardRead e.val.1 e.val.2) hg x).trans
      (coded own T pol F O s small t lab ac P (.inl ⟨e.val.1,_⟩) h k)
  have pinned (u:Bₚ):y (.inr (u.val,true))=k u:=
    (physical_spin F O D s small t lab ac (P.pinRead u.val) u.property x).trans
      (coded own T pol F O s small t lab ac P (.inr u) h k)
  let f (v:Vert F O g):R:=table (N:=network own T pol) v.val c (fun e=>y e.val)
  change (∏v,f v)=_
  rw [←(ExposedOrdinary.rows own T pol F O g).prod_comp f,Fintype.prod_sum_type,Fintype.prod_sum_type]
  change (∏v:Old own T pol F O g,table (N:=network own T pol) (.inl v.val) c (fun e=>y e.val))*
     ((∏u:Free own T pol F O g,table (N:=network own T pol) (.inr (u.val,false)) c (fun e=>y e.val))*
      ∏u:Bₚ,table (N:=network own T pol) (.inr (u.val,true)) c (fun e=>y e.val))=_
  simp_rw [unary];simp only [Bool.false_eq_true,if_false,prod_const_one,one_mul,if_true]
  apply congrArg₂ (·*·)
  · apply prod_congr rfl;intro v _;exact old own T pol v.val c _ _ (hardRead v)
  · apply prod_congr rfl;intro u _;rw [show y (unaryPort own T pol u.val true).val=k u from pinned u]

#print axioms rows_value
end Paper7.PermissionExposedSoftRows

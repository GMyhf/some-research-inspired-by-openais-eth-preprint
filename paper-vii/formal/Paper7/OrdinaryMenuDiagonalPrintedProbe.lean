import Paper7.OrdinaryMenuDiagonalScalarDigits
import Paper7.AlgebraNativeOriginalScalar

/-! The fixed exposing address uses ordinal zero of the original binary
power-basis interpolation list. Its scalar modulus and all probe points
are produced from the public padded-file clock independently of signs. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.Literal.Geometry
open NativeNetwork NativePackets NativeMesh NativeShadow NativeOrder NativeScalar TruncatedProbeMenu
open DefinitionalCNF CNFCloning OrdinaryPermissions OrdinaryMenuPublic
open scoped Classical Polynomial
variable {X:Type} [Fintype X] (H:Geometry X)

abbrev fieldScale:=2^H.lam_
abbrev probeCount:=H.mass_*(2^(H.k+2+1)-1)+1
abbrev spec:=originalSpec H.fieldScale
theorem positive_degree:0<H.spec.f.natDegree:=by
  rw [original_degree]
  have p:0<PermissionModulusSchedule.log_ H.fieldScale:=(PermissionModulusSchedule.bounds _).2.2.1
  change 0<4*PermissionModulusSchedule.log_ H.fieldScale
  omega
private theorem probe_room:H.probeCount≤2^(PermissionModulusSchedule.degree H.fieldScale):=by
  have on_:0<H.lam_/131072:=H.original_clock.1
  have ar:2*(H.lam_/131072)=H.k+2:=H.active
  have factor:2^H.lam_=2^(H.lam_-2)*4:=by
    calc _=2^(H.lam_-2+2):=congrArg (2^·) (by omega)
         _=_:=pow_add _ _ _
  have volume:H.mass_≤H.fieldScale:=by
    rw [H.wire_total]
    change 3*2^(H.lam_-2)≤2^H.lam_
    rw [factor];omega
  have mesh:2^(H.k+2+1)≤H.fieldScale:=Nat.pow_le_pow_right (by decide) (by omega)
  have pos:0<2^(H.k+2+1):=Nat.two_pow_pos _
  have one:1≤H.fieldScale:=Nat.two_pow_pos _
  have square:H.probeCount≤H.fieldScale^2:=by
    calc _≤H.fieldScale*(2^(H.k+2+1)-1)+H.fieldScale:=Nat.add_le_add (Nat.mul_le_mul_right _ volume) one
         _=H.fieldScale*2^(H.k+2+1):=by rw [←Nat.mul_succ];exact congrArg (H.fieldScale*·) (by omega)
         _≤H.fieldScale^2:=by rw [pow_two];exact Nat.mul_le_mul_left _ mesh
  apply point_capacity _ _ (square.trans ?_)
  exact (Nat.pow_le_pow_left (Nat.le_max_right _ _) 2).trans
    (Nat.pow_le_pow_right ((Nat.le_trans (by decide:1≤2) (Nat.le_max_left 2 _))) (by decide:2≤4))

def nativePoints (_:Points (H.k+2) H.depth_) (j:Fin H.probeCount):Coeff H.spec.f 1:=
  algebraMap (Integral H.spec) (Coeff H.spec.f 1) (originalPoint H.fieldScale H.probeCount j)
theorem separatedPoints (t:Points (H.k+2) H.depth_):NativeProbes.Separated (H.nativePoints t):=by
  intro i j ne
  unfold nativePoints
  rw [←map_sub]
  exact ((original_separated H.fieldScale H.probeCount H.probe_room) i j ne).map _
theorem firstZero (t:Points (H.k+2) H.depth_):H.nativePoints t (0:Fin H.probeCount)=0:=by
  change algebraMap _ _ (AdjoinRoot.mk _ (PermissionModulusPoints.poly _ (0:ℕ)))=0
  simp [PermissionModulusPoints.poly,PermissionModulusLift.scalar]

variable (G:CNF X) (eq_:incidences H.shape=incidences G)
def postedWord (q:ℕ):=H.constantWord G eq_ H.spec.monic H.positive_degree (by decide:0<1)
  H.nativePoints H.separatedPoints q 0 (γ H.k 0)
theorem postedDigits (q:ℕ) (i:Fin (H.k+2+1)):(H.postedWord G eq_ q).val.testBit i.val=(Nat.card (model G)).testBit i.val:=
  H.lowDigits G eq_ H.spec.monic H.positive_degree (by decide:0<1) H.nativePoints H.separatedPoints q 0 (H.firstZero H.meshOne) i
theorem postedBit:(H.postedWord G eq_ (Fintype.card X+H.units)).val.testBit 0=(Nat.card (model G)).testBit 0:=
  H.postedDigits G eq_ _ (0:Fin (H.k+2+1))
end Paper7.OrdinaryMenuDiagonal.Literal.Geometry
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.separatedPoints
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.firstZero
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.postedDigits
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.postedBit

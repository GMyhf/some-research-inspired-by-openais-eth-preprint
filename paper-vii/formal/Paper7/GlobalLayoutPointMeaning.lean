import Paper7.GlobalLayoutPointRead
import Paper7.GlobalLayoutReadout
import Paper7.NativeDfsOriginChildren
import Paper7.NativeDfsCreationPrecision
import Paper7.AlgebraNativeScalarWord

/-! Each actual reply word supplies the ordinate, in its native two
power-basis coordinates. Arbitrary separated points are allowed. -/
noncomputable section
namespace Paper7.GlobalLayout.Words
open NativeOrder NativeShadow NativeNetwork NativeMesh NativePackets NativeBudget NativeDfsOrigin TruncatedProbeMenu
open NativeDfsActive.Placed PermissionJetRingRegisters NativeCauchy Polynomial
open scoped Polynomial Classical
structure Instance where
  f:Base[X]
  hm:f.Monic
  n:ℕ
  deg:f.natDegree=n+1
  ir:Irreducible (f.map PermissionCoordinateUnramified.red)
  ell:ℕ
  hl:0<ell
  N:Net (Coeff f ell)
  p:ℕ
  z:Relation.Reply (Coeff f ell) N p
abbrev G (a:Instance):=a.z.g
def hd (a:Instance):0<a.f.natDegree:=by rw [a.deg];omega
abbrev D (a:Instance):=numericOrder a.hm (hd a) a.ell
abbrev Row (a:Instance):=NativeDfsOrigin.Row (G a).a (G a).u (wires (G a).F.P)
abbrev b (a:Instance):=twoBasis a.hm (hd a) a.ell
def zero_ (a:Instance):Fin a.f.natDegree×Fin a.ell:=(⟨0,hd a⟩,⟨0,a.hl⟩)
def width (a:Instance) (t:(G a).Point):=a.p+1+extra (wires (G a).F.P) t
theorem index_eq (a:Instance) (t:(G a).Point):(G a).index a.p t+1=width a t:=by unfold width Frozen.index;omega
def transfer {R:Type} [CommRing R] {r s:ℕ} (h:r=s) (q:NativeWords.Word R r):NativeWords.Word R s:=h ▸ q
theorem transfer_reduce {R:Type} [CommRing R] {r s:ℕ} (h:r=s) (v:R):transfer h (NativeWords.reduce R r v)=NativeWords.reduce R s v:=by subst s;rfl
def samples (a:Instance) (t:(G a).Point) (j:(G a).Probe):AlgebraWord a.f (width a t) a.ell:=
    NativeWordJet.equiv (AdjoinRoot a.f) _ a.ell (transfer (index_eq a t) (a.z.samples t j))
def nodes (a:Instance) (t:(G a).Point) (j:(G a).Probe):AlgebraWord a.f (width a t) a.ell:=
    reduceAt a.f _ a.ell ((G a).probes t j)
abbrev size_ (a:Instance):=wires (G a).F.P*(2^((G a).a+1)-1)+1
def pad {Z:Type} [Zero Z] {n:ℕ} (v:Fin n→Z) (i:ℕ):Z:=if h:i<n then v ⟨i,h⟩ else 0
theorem pad_fin {Z:Type} [Zero Z] {n:ℕ} (v:Fin n→Z) (i:Fin n):pad v i.val=v i:=dif_pos i.isLt

def task (a:Instance) (r:Row a):PointRead.Job where
  f:=a.f
  hm:=a.hm
  n:=a.n
  deg:=a.deg
  ir:=a.ir
  w:=width a r.1
  ell:=a.ell
  N:=size_ a
  row:=r.2.val
  hw:=by unfold width;omega
  hl:=a.hl
  hn:=Nat.succ_pos _
  x:=pad (nodes a r.1)
  y:=pad (samples a r.1)
  sep:=by
    intro i j ne;change IsUnit (pad (nodes a r.1) i.val-pad (nodes a r.1) j.val);rw [pad_fin,pad_fin];unfold nodes;rw [←map_sub]
    exact ((G a).separated r.1 i j ne).map _

theorem ordinate (a:Instance) (h:Relation.Legal (D a) a.p a.z) (t:(G a).Point) (j:(G a).Probe):
    samples a t j=((localPoly (G a).F t).map (reduceAt a.f (width a t) a.ell)).eval (nodes a t j):=by
  rw [samples,h t j,ProbeAccess.word,transfer_reduce]
  change reduceAt a.f _ a.ell ((localPoly (G a).F t).eval ((G a).probes t j))=_
  exact (eval₂_at_apply ..).symm.trans (eval_map ..).symm

theorem scalar (a:Instance) (h:Relation.Legal (D a) a.p a.z) (r:Row a):
    PointRead.scalar (task a r)=reduce (width a r.1) ((b a).repr (chartEntry (G a) r) (zero_ a)):=by
  let L:=(localPoly (G a).F r.1).map (reduceAt a.f (width a r.1) a.ell)
  have eq:PointRead.P (task a r)=L:=by
    change NativeProbes.interpolate (fun i:Fin (size_ a)=>pad (nodes a r.1) i.val) (fun i=>pad (samples a r.1) i.val)=_
    simp only [pad_fin]
    simp_rw [ordinate a h]
    apply NativeProbes.interpolate_exact
    · intro i j ne;unfold nodes;rw [←map_sub];exact ((G a).separated r.1 i j ne).map _
    · exact natDegree_map_le.trans_lt (NativeDfsOrigin.local_degree (D a) (G a) (toRational_injective a.hm a.ell) _)
  unfold PointRead.scalar PointRead.field_;rw [eq]
  change array a.f a.hm a.deg (L.coeff r.2.val) 0 0=_
  rw [show L.coeff r.2.val=reduceAt a.f (width a r.1) a.ell (chartEntry (G a) r) from coeff_map ..]
  exact coords a.f a.hm a.deg _ _ _ ⟨0,a.hl⟩ ⟨0,Nat.succ_pos _⟩
end Paper7.GlobalLayout.Words
#print axioms Paper7.GlobalLayout.Words.scalar

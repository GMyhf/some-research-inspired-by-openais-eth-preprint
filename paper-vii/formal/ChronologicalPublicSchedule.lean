import ChronologicalConcrete
import NativeMeasuredSchedule

/-! The chronological clone changes signs' positions along the equality
cycles, not public sizes. Aligned measured scale/exponents do not imply
aligned weighted scalars. -/
noncomputable section
namespace Paper7.DiagonalCompose.ChronologicalConcrete
open DefinitionalCNF CNFCloning PermissionDiagonalGeometry PermissionDiagonalOrder
  PermissionDiagonalOriginal PermissionDiagonalSource PermissionUniversalAugmentedSize
open Paper7.DiagonalCompose.MeasuredEdges
open scoped Classical
attribute [local instance] Classical.propDecidable

def publicLayout (q : SignedThree) (p H dt : Nat) (full : Bool) : CP131.DiagonalRaw.Header :=
  let G := concrete q
  let j := q.n+1
  let w := sourceWidth G j p H dt
  ⟨w,q.n+2,k₀ G j,(if full then PermissionDiagonalProbe.exterior G j w+b₃ G j w else b₃ G j w),
    b₅ G j,PermissionUniversalAugmentedSize.old G,q.n⟩

theorem actual_schedule (q : SignedThree) (p H dt : Nat) (full : Bool) :
    CP131.DiagonalRaw.measure q.n q.cnf.length (total q.cnf) p H dt full=
      publicLayout q p H dt full := by
  let G0 := concrete q
  let n := q.n
  let j := n+1
  let v := n+total q.cnf
  let h := total q.cnf+2*v
  let bank := (h*j+1)/2
  let hits := h+4*bank
  let nodes := v+(q.cnf.length+v)+5*bank
  let mass := PermissionUniversalSchedule.mass (PermissionDiagonalSchedule.lam nodes (2*hits))
  let width := PermissionDiagonalSchedule.width nodes (2*hits)
  let w := sourceWidth G0 j p H dt
  obtain ⟨cls,tot⟩ := shapes q
  have vs : Fintype.card (Carrier q)=v := Fintype.card_fin _
  have count : PermissionUniversalAugmentedSize.old G0=h := (measured G0).trans tot
  have bankEq : PermissionDiagonalGeometry.bank G0 j=bank := by
    change (total G0*j+1)/2=_
    rw [show total G0=h from tot]
  have hitEq : Fintype.card (Position (G G0 j))=hits := by
    rw [PermissionDiagonalPorts.positions,show Fintype.card (Position G0)=h from count,bankEq]
  have tEq : total (G G0 j)=hits := (measured _).symm.trans hitEq
  have sz : s₁ G0 j=nodes := by
    change Fintype.card (Carrier q)+G0.length+5*(PermissionDiagonalGeometry.bank G0 j)=_
    rw [vs,show G0.length=q.cnf.length+v from cls,bankEq]
  have mm : m₁ G0 j=2*hits := by unfold m₁;rw [tEq]
  have ma : mass_ G0 j=mass := by change PermissionUniversalSchedule.mass (PermissionDiagonalSchedule.lam _ _)=_;rw [sz,mm]
  have wd : order_ G0 j+2=width := (span G0 j).trans (by rw [sz,mm])
  have realWidth : w=p+8*H*dt+8*mass*(width+1) := by
    change p+8*H*dt+8*mass_ G0 j*(order_ G0 j+2+1)=_;rw [ma,wd]
  have pairs := paired G0 j
  have selected : Fintype.card (Keep G0 j)=h*(n+2) := by
    rw [Fintype.card_prod,Fintype.card_fin,show Fintype.card (Position G0)=h from count]
  have spare : b₅ G0 j=hits-h*(n+2) := by
    change Fintype.card (PermissionDiagonalGeometry.Spare G0 j)=_
    rw [selected,hitEq] at pairs
    omega
  have twos : k₀ G0 j=hits+(hits-h*(n+2)) := by
    change Fintype.card (Position (G G0 j))+b₅ G0 j=_
    rw [hitEq,spare]
  have threes := PermissionDiagonalCensus.three_count G0 j w
  rw [ma,hitEq,spare] at threes
  have ext := PermissionDiagonalCensus.all_other G0 j w
  rw [ma] at ext
  change (⟨p+8*H*dt+8*mass*(width+1),n+2,hits+(hits-h*(n+2)),_,hits-h*(n+2),h,n⟩:CP131.DiagonalRaw.Header)=
    ⟨w,n+2,k₀ G0 j,if full then PermissionDiagonalProbe.exterior G0 j w+b₃ G0 j w else b₃ G0 j w,b₅ G0 j,PermissionUniversalAugmentedSize.old G0,n⟩
  rw [twos,spare,count,threes,ext,realWidth]

theorem same_public_header (q : SignedThree) (p H dt : Nat) (full : Bool) :
    CP131.DiagonalRaw.actual q.cnf p H dt full=publicLayout q p H dt full :=
  (CP131.DiagonalRaw.exactHeader q.cnf p H dt full).symm.trans (actual_schedule q p H dt full)

theorem real_chronological_precision (q : SignedThree) (p H dt : Nat) (full : Bool) :
    8*mass_ (concrete q) (q.n+1) < (CP131.DiagonalRaw.actual q.cnf p H dt full).width := by
  rw [same_public_header]
  exact precision (concrete q) (q.n+1) p H dt

#print axioms actual_schedule
#print axioms same_public_header
#print axioms real_chronological_precision
end Paper7.DiagonalCompose.ChronologicalConcrete

import Paper7.OrdinaryMenuOriginalPointPayload
import Paper7.OrdinaryMenuSmallProbeCoverage

/-! A complete probe bit on the two physical clause packings depends on
its original modulus, field dimension, point ordinal and nominal width.
Use the actual number of ordinary records in the printed modulus for
all retained points, including active inputs below the asymptotic cut. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.Payload
open NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original
open TruncatedProbeMenu PermissionModulusSchedule PermissionJetRingRegisters
open OrdinaryMenuDecode NativeNetwork NativePackets SourceSeats SourceFormula SourceHost
open scoped Polynomial Classical

abbrev Kernel:=(f:Base[X])→(ell:ℕ)→NativeOrder.Coeff f ell→NativeOrder.Coeff f ell
private def read_ (F:Kernel) (f:Base[X]) (n e:ℕ) (hf:f.Monic) (hn:f.natDegree=n+1)
    (w ell k r c b:ℕ):Bool:=
  let v:=F f ell (NativeDfsProbe.Integral.liftPoint f ell e k)
  (array f hf hn (Placed.reduceAt f w ell v) r c).val.testBit b

def digit (F:Kernel) (d:Probe.Data) (r c b:ℕ):Bool:=
  read_ F d.f d.n (degree d.s) d.hm d.deg d.w d.ell d.i r c b

private theorem equal_digits (F:Kernel) {f g:Base[X]} {n m i j:ℕ}
    (same:f=g) (dim_:n=m) (size:i=j) (hf:f.Monic) (hg:g.Monic)
    (hn:f.natDegree=n+1) (hm:g.natDegree=m+1) (w ell k r c b:ℕ):
    read_ F f n i hf hn w ell k r c b=read_ F g m j hg hm w ell k r c b:=by
  cases same
  cases dim_
  cases size
  rfl

theorem original_digit (F:Kernel) (d:Probe.Data) (s:ℕ) (h:degree d.s=degree s) (r c b:ℕ):
    digit F d r c b=digit F (withSize d s h) r c b:=by
  have n:n0 d.s=n0 s:=Nat.add_right_cancel (((dim d.s).symm.trans h).trans (dim s))
  exact equal_digits F (identical h) n h d.hm (withSize d s h).hm d.deg (withSize d s h).deg
    d.w d.ell d.i r c b

def signed (l:Layout) (t:FinitePrecision.Word (l.a+1)):Kernel:=fun f ell z=>
  let T:=physicalTable l.p.F (fun _ _=>(1:NativeOrder.Coeff f ell))
  let F:=packed (sideOwner l.p.F) (rows l.p) (cols l.p) T (places l.p) l.pos l.room
  deformation F.P (leftValue F) (rightValue F) (weights F.P t z)

open Boundary.Literal in
def positive (n:Physical):Kernel:=fun f ell z=>
  let T:=physicalTable n.p.F (fun _ _=>(1:NativeOrder.Coeff f ell))
  let N:=SourceSeats.host (sideOwner n.p.F) (rows n.p) (cols n.p) T (copies_ n.p)
  let F:=pack N (Boundary.placement (sideOwner n.p.F) (rows n.p) (cols n.p) (places n.p) n.active n.scarce)
  deformation F.P (leftValue F) (rightValue F) (weights F.P n.t z)

theorem signed_answer {δ:ℕ} (q:Layout.Native.Bounded.Ask δ) (dyadic:q.n.d.s=2^Nat.clog 2 q.n.l.variables_):
    ∃h:degree q.n.d.s=degree q.n.l.variables_,q.answer=digit (signed q.n.l q.n.t)
      (withSize q.n.d q.n.l.variables_ h) q.c.r.val q.c.i.val q.digit.val:=by
  obtain ⟨h,_⟩:=small_linear q.n.l q.n.d dyadic
  exact ⟨h,original_digit (signed q.n.l q.n.t) q.n.d _ h q.c.r.val q.c.i.val q.digit.val⟩

open Boundary.Literal in
theorem positive_answer {δ:ℕ} (q:Physical.Bounded.Ask δ) (dyadic:q.n.d.s=2^Nat.clog 2 q.n.obj.v):
    ∃h:degree q.n.d.s=degree q.n.obj.v,q.answer=digit (positive q.n)
      (withSize q.n.d q.n.obj.v h) q.c.r.val q.c.i.val q.digit.val:=by
  obtain ⟨h,_⟩:=small_positive q.n q.n.d dyadic
  exact ⟨h,original_digit (positive q.n) q.n.d _ h q.c.r.val q.c.i.val q.digit.val⟩

#print axioms signed_answer
#print axioms positive_answer
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.Payload

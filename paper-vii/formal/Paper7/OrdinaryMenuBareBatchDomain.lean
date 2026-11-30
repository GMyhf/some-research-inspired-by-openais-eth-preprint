import Paper7.OrdinaryMenuBareListedPositions

/-! The issued permission queries are exactly the four-field physical complete-probe requests, with the whole original input word as their source. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.FixedSigns
open NormalBarrier.QuotientRecovery NativeDfsControl NativeDfsControl.Files NativeMesh
open NativeDfsActive NativeDfsSchedule PermissionModulusSchedule
open LiteralFiles LiteralFiles.Layout LiteralFiles.Layout.RootJob LiteralFiles.FiniteRoot
open FiniteRoot.PhysicalDigits OrdinaryMenuDiagonal.PermissionRaw
private abbrev three_ : 3≤3:=by decide

private theorem invert {a b u v:ℕ} (size:a=b) (levels:u=v):
    Function.Surjective (Payload.toPoint size levels):=by
  cases size
  cases levels
  exact Function.surjective_id

private theorem point_surjective (j:RootJob 3):Function.Surjective (SignedGrid.point three_ j):=
  invert _ _

private theorem public_word (w:Files.Word) {t t' q q' c c' i i':ℕ}
    (node:t=t') (probe:q=q') (coeff:c=c') (digit:i=i'):
    Explicit.address w (tally t) (tally q) (tally c) (tally i)=
      Explicit.address w (tally t') (tally q') (tally c') (tally i'):=by
  cases node
  cases probe
  cases coeff
  cases digit
  rfl

private theorem actual_grid (j:RootJob 3) (w:Files.Word) (t:(j.grid three_).z.points)
    (q:Fin ((j.grid three_).count t)) (c:Fin (degree j.l.scale)) (i:Fin ((j.grid three_).w t))
    (hi:j.l.M/16 ≤ i.val):
    Explicit.address w (tally t.val.val) (tally q.val) (tally c.val) (tally i.val)∈
      PublicQueries.requests w (signedShape j.l):=by
  obtain ⟨u,rfl⟩:=point_surjective j t
  let k:=Fin.cast (SignedGrid.many three_ j u) q
  let b:=Fin.cast (j.l.actual_degree 3 j.cut) c
  let d:=Fin.cast (SignedGrid.clock three_ j u) i
  have kname:k.val=q.val:=Fin.coe_cast (SignedGrid.many three_ j u) q
  have bname:b.val=c.val:=Fin.coe_cast (j.l.actual_degree 3 j.cut) c
  have dname:d.val=i.val:=Fin.coe_cast (SignedGrid.clock three_ j u) i
  apply (PublicQueries.occurs j.l w _).mpr
  exact ⟨u,k,b,d,hi.trans_eq dname.symm,
    public_word w (SignedGrid.listed three_ j u).symm kname bname dname⟩

private theorem original_group (q:Group three_) (w:Files.Word):
    Explicit.address w (Explicit.Linear.node three_ q) (Explicit.Linear.probe three_ q)
      (Explicit.Linear.coord three_ q) (Explicit.Linear.digit three_ q)∈
      PublicQueries.requests w (signedShape q.1.1.l):=
  actual_grid q.1.1 w (point three_ q.1) (rowPair three_ q).1 (rowPair three_ q).2
    (hit three_ q).digit (Nat.le_add_left (cutoff_ q.1.1) (localPair three_ q).2.val)

theorem exact_batch (a:Host) (w:Files.Word):
    w∈batch a ↔ w∈PublicQueries.requests (file a) (signedShape (root a).l):=by
  constructor
  · intro member
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp member
    exact original_group (group_ (⟨a,i⟩:Query)) (file a)
  · exact all_legal a w

#print axioms exact_batch
end Paper7.OrdinaryMenuPublic.FixedSigns

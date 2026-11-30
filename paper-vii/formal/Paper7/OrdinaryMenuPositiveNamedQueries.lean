import Paper7.OrdinaryMenuOriginalBoundaryBits

/-! Individual numerical points on the positive-only layout have exactly
the original four-field addresses, without a point-list rank in the
external query. Read the complete ordinate in the true power basis. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit.Positive.Original
open Layout Layout.RootJob NativeDfsControl NativeDfsControl.Files PermissionModulusSchedule
open Boundary.Literal.Original PermissionJetRingRegisters
variable {δ:ℕ} (three:3≤δ)

def numerical (j:RootJob δ) (t:(Boundary.Literal.Original.grid three j).z.points) (q:Fin ((Boundary.Literal.Original.grid three j).count t))
    (c:Fin (degree j.l.scale)) (i:Fin ((Boundary.Literal.Original.grid three j).w t)):Bool:=
  let g:=Boundary.Literal.Original.grid three j
  (array g.f g.hm g.deg (g.ordinate t q.val) 0 c.val).val.testBit i.val

theorem all_points {C e:ℕ} {T:Files.Word→Bool} (read:LargeCorrect (δ:=δ) three C e T)
    (j:RootJob δ) (w tail:Files.Word) (ok:PermissionIndexedFile.parse w=some (⟨j.l.p.n,j.l.p.F⟩,tail))
    (cap:j.l.p.n≤C*(w.length+1)^e) (t:(Boundary.Literal.Original.grid three j).z.points) (q:Fin ((Boundary.Literal.Original.grid three j).count t))
    (c:Fin (degree j.l.scale)) (i:Fin ((Boundary.Literal.Original.grid three j).w t)) (high:(j.l.M / (4*2^j.l.a)) ≤ i.val):
    T (address w (tally t.val.val) (tally q.val) (tally c.val) (tally i.val))=numerical three j t q c i:=by
  let r:Address δ three:=⟨j,t,q,c,i,high⟩
  apply (read r w tail ok cap).trans
  let g:=Boundary.Literal.Original.grid three j
  change (array g.f g.hm g.deg _ 0 c.val).val.testBit i.val=
    (array g.f g.hm g.deg (g.ordinate t q.val) 0 c.val).val.testBit i.val
  exact congrArg (fun v=>(array g.f g.hm g.deg v 0 c.val).val.testBit i.val)
    (Boundary.Literal.Original.value three j ⟨t,q⟩).symm
#print axioms all_points
end Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit.Positive.Original

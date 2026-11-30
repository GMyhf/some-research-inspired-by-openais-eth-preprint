import Paper7.OrdinaryMenuOriginalLinearBits

/-! The four externally supplied coordinates give the actual large-root probe bit on the signed layout. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsSchedule
open PermissionModulusSchedule PermissionJetRingRegisters
namespace LiteralFiles.Explicit.Linear.Original
open Layout Layout.RootJob
variable {δ:ℕ} (three:3≤δ)
def numerical (j:RootJob δ) (t:(j.grid three).z.points) (q:Fin ((j.grid three).count t))
    (c:Fin (degree j.l.scale)) (i:Fin ((j.grid three).w t)):Bool:=
  let g:=j.grid three
  (array g.f g.hm g.deg (g.ordinate t q.val) 0 c.val).val.testBit i.val

theorem measured {C e:ℕ} {T:Files.Word→Bool} (read:LargeCorrect (δ:=δ) three C e T)
    (z:High_ (δ:=δ) three) (w tail:Files.Word)
    (ok:PermissionIndexedFile.parse w=some (⟨z.val.1.1.1.1.l.p.n,z.val.1.1.1.1.l.p.F⟩,tail))
    (cap:z.val.1.1.1.1.l.p.n≤C*(w.length+1)^e):
    T (fullAddress three w z)=bit_ three z.val:=
  (congrArg T (full_fields three w z)).symm.trans
    ((read (member_ three z) w tail ok cap).trans (full_value three z))

theorem all_points {C e:ℕ} {T:Files.Word→Bool} (read:LargeCorrect (δ:=δ) three C e T)
    (j:RootJob δ) (w tail:Files.Word) (ok:PermissionIndexedFile.parse w=some (⟨j.l.p.n,j.l.p.F⟩,tail))
    (cap:j.l.p.n≤C*(w.length+1)^e) (t:(j.grid three).z.points) (q:Fin ((j.grid three).count t))
    (c:Fin (degree j.l.scale)) (i:Fin ((j.grid three).w t)) (high:j.l.M/16 ≤ i.val):
    T (address w (tally t.val.val) (tally q.val) (tally c.val) (tally i.val))=numerical three j t q c i:=by
  obtain ⟨k,rfl⟩:∃k:Fin (many three j),point three ⟨j,k⟩=t:=
    (Point.Menu.order (widthA three j) (widthU three j)).surjective t
  let z:High_ three:=⟨⟨⟨⟨⟨j,k⟩,q⟩,c⟩,i⟩,decide_eq_false (Nat.not_lt.mpr high)⟩
  exact measured three read z w tail ok cap
#print axioms all_points
end LiteralFiles.Explicit.Linear.Original
end Paper7.OrdinaryMenuPublic

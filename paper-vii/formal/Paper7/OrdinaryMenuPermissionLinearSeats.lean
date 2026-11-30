import Paper7.OrdinaryMenuShapePhysicalSeats
import Paper7.OrdinaryMenuShapeCompletedFile
import Paper7.OrdinaryMenuLocalDegree

/-! The actual linear geometry of every active order, taken over the
complete original sign cube. The signed physical formula's entire wire
permutation and both of its endpoint lists agree at every public seat. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.PermissionRaw
open OrdinaryMenuPublic OrdinaryMenuPublic.LiteralFiles OrdinaryMenuPublic.LiteralFiles.Layout
attribute [local irreducible] GlobalParityCompleteHost.form GlobalParitySignedHost.raw

abbrev linearLayout (j:Job) (live:SourceSchedule.cutoff 3≤lam (formula j)):Layout:=
  layoutOf (formula j) 3 (by decide) (GlobalParityHostBounds.formed j.d j.K j.s).1 live

def wireBank (l:Layout):List (ℕ×ℕ×ℕ):=List.ofFn (fun i:Fin l.M=>
  let v:Layout.Site:=⟨l,i⟩
  ((id_ v).val,(leftID v).val,(rightID v).val))

private theorem same_bank (u v:Layout) (geo:LiteralFiles.old u.p=LiteralFiles.old v.p) (level:lam u.p=lam v.p):wireBank u=wireBank v:=by
  let total:=fun a h=>(seats a 64 (2*OrdinaryMenu.baselineQuarter a h)).n
  have a:u.a=v.a:=congrArg LabelFiles.Graph.a geo
  have h:u.h=v.h:=congrArg₂ OrdinaryMenu.batches level a
  have size_:u.M=v.M:=congrArg₂ total a h
  apply List.ext_getElem
  · simpa only [wireBank,List.length_ofFn] using size_
  · intro k one two
    have i:k<u.M:=by simpa only [wireBank,List.length_ofFn] using one
    have j:k<v.M:=by simpa only [wireBank,List.length_ofFn] using two
    obtain ⟨id,ends⟩:=Shape.public_seat ⟨u,⟨k,i⟩⟩ ⟨v,⟨k,j⟩⟩ geo level rfl
    simpa only [wireBank,List.getElem_ofFn] using Prod.ext id ends

theorem fixed_layout (j z:Job) (order:j.d=z.d) (a:SourceSchedule.cutoff 3≤lam (formula j))
    (b:SourceSchedule.cutoff 3≤lam (formula z)):
    wireBank (linearLayout j a)=wireBank (linearLayout z b) ∧
      Shape.wires (formula j)=Shape.wires (formula z) ∧ Shape.forcedWord (formula j)=Shape.forcedWord (formula z):=
  ⟨same_bank _ _ (Shape.graph _ _ (shape j z order).1 (shape j z order).2) (clock j z order),fixed_topology j z order⟩

#print axioms fixed_layout
end Paper7.OrdinaryMenuDiagonal.PermissionRaw

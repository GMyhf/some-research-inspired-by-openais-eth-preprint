import Paper7.DegreeThreePlaneCellRoles
import Paper7.DegreeThreePlaneArcBanks

/-! Number every newly allocated vertex at a phase. At a seam half
of a ladder remains at the preceding contact, while the other half
belongs to the following one. Each of the two unpaired half-ladders
belongs to its original occurrence. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry
open Numeric Numeric.Trace PlaneCross
abbrev Fresh (c:ℕ):Type:=(Bool×Fin 4)⊕(Fin c×SwapTile.Role)
namespace Fresh
def offset {c:ℕ}:Fresh c→ℕ
  | .inl (false,u)=>8*c+2*u.val
  | .inl (true,u)=>8*c+8*(4*c)+2*u.val+1
  | .inr (j,.inl (r,b))=>8*j.val+2*r.val+b.val
  | .inr (j,.inr (.inl (r,u)))=>8*c+8*(4*j.val+r.val+1)+2*u.val
  | .inr (j,.inr (.inr (r,u)))=>8*c+8*(4*j.val+r.val)+2*u.val+1

theorem bound {c:ℕ} (x:Fresh c):offset x<40*c+8:=by
  rcases x with ⟨_|_,u⟩|⟨j,⟨r,b⟩|⟨r,u⟩|⟨r,u⟩⟩ <;>dsimp [offset] <;>omega

theorem injects {c:ℕ}:Function.Injective (@offset c):=by
  rintro (⟨_|_,u⟩|⟨j,⟨r,b⟩|⟨r,u⟩|⟨r,u⟩⟩) (⟨_|_,u'⟩|⟨j',⟨r',b'⟩|⟨r',u'⟩|⟨r',u'⟩⟩) h <;>
    simp only [offset] at h <;>
    (try simp only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,Fin.ext_iff,true_and]) <;>
    (first | exfalso;omega | repeat' constructor <;>omega)
  all_goals omega

def slot {c:ℕ} (x:Fresh c):Fin (40*c+8):=⟨offset x,bound x⟩
def numbers (c:ℕ):Fresh c≃Fin (40*c+8):=by
  apply Equiv.ofBijective slot
  apply (Fintype.bijective_iff_injective_and_card slot).mpr
  constructor
  · exact fun _ _ eq=>injects (congrArg Fin.val eq)
  · simp [Fresh,SwapTile.Role,Fintype.card_sum,Fintype.card_prod];omega
theorem number {c:ℕ} (x:Fresh c):((numbers c) x).val=offset x:=rfl
end Fresh
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.Fresh.numbers

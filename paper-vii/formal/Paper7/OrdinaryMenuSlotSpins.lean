import Paper7.NativePhysicalSlots

/-! A vertex reads its incident spins in the order of the occupied
physical slots. The original row tag is computed after the variable
and clause prefixes of the ordinary formula. -/
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout

inductive Kind | copy | clause | free deriving DecidableEq
def byID (n old j : ℕ) : Kind :=
  if j<n then .copy else if j<old then .clause else if (j-old)%2=1 then .clause else .free

end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout

namespace Paper7.OrdinaryMenuProbe.SlotSpins
open NativePhysicalSlots
variable {m : ℕ} {E : Type} (names : Fin m≃E) (hit : Fin m→Bool) (x : List Bool)

def spin (xs : List Bool) (j : ℕ) : Bool := xs[j]?.getD false
def read (e : E) : Bool :=
  let i:=names.symm e
  if h:hit i then spin x (ordinal hit i h).val else false
theorem pointed (i : Fin m) (h : hit i=true) :
    read names hit x (names i)=spin x (ordinal hit i h).val := by
  simp only [read,Equiv.symm_apply_apply,dif_pos h]
theorem selected (j : Fin (slots hit).length) :
    read names hit x (names (physical hit j))=spin x j.val := by
  rw [pointed names hit x _ (occupied hit j),ordinal_occupied]
theorem all_ (b : Bool) :
    (∀e,hit (names.symm e)=true → read names hit x e=b) ↔
      ∀j:Fin (slots hit).length,spin x j.val=b := by
  constructor
  · intro h j
    rw [←selected names hit x j]
    apply h
    rw [Equiv.symm_apply_apply]
    exact occupied hit j
  · intro h e keep
    obtain ⟨i,rfl⟩:=names.surjective e
    rw [Equiv.symm_apply_apply] at keep
    rw [pointed names hit x i keep]
    exact h _
theorem any_ (sign : E→Bool) :
    (∃e,hit (names.symm e)=true ∧ read names hit x e=sign e) ↔
      ∃j:Fin (slots hit).length,spin x j.val=sign (names (physical hit j)) := by
  constructor
  · rintro ⟨e,keep,yes⟩
    obtain ⟨i,rfl⟩:=names.surjective e
    rw [Equiv.symm_apply_apply] at keep
    refine ⟨ordinal hit i keep,?_⟩
    rw [occupied_ordinal,←pointed names hit x i keep]
    exact yes
  · rintro ⟨j,yes⟩
    refine ⟨_,?_,(selected names hit x j).trans yes⟩
    rw [Equiv.symm_apply_apply]
    exact occupied hit j

end Paper7.OrdinaryMenuProbe.SlotSpins
#print axioms Paper7.OrdinaryMenuProbe.SlotSpins.all_
#print axioms Paper7.OrdinaryMenuProbe.SlotSpins.any_

import CrosswalkStitch

namespace SharpETH.Crosswalk.Layout

def keep {h : Nat} : Fin h ↪ Fin (h + 2) where
  toFun i := ⟨i.val, by omega⟩
  inj' := by intro a b eq; apply Fin.ext; exact congrArg (fun j : Fin (h+2) => j.val) eq

def countSlot (h : Nat) : Fin (h + 2) := ⟨h, by omega⟩
def answerSlot (h : Nat) : Fin (h + 2) := ⟨h + 1, by omega⟩

def finishOn {h : Nat} (v p : Fin h) (distinct : v ≠ p) :
    Fin 4 ↪ Fin (h + 2) where
  toFun i := if i = 0 then keep v else if i = 1 then keep p
    else if i = 2 then countSlot h else answerSlot h
  inj' := by
    intro a b ab
    have vlim := v.isLt
    have plim := p.isLt
    have diff : v.val ≠ p.val := fun eq => distinct (Fin.ext eq)
    fin_cases a <;> fin_cases b <;> first | rfl |
      (exfalso; have vv := congrArg Fin.val ab
       simp [keep, countSlot, answerSlot] at vv <;> omega)

@[simp] theorem finish_value {h : Nat} (v p : Fin h) (d : v ≠ p) :
    finishOn v p d 0 = keep v := by simp [finishOn]
@[simp] theorem finish_presence {h : Nat} (v p : Fin h) (d : v ≠ p) :
    finishOn v p d 1 = keep p := by simp [finishOn]
@[simp] theorem finish_count {h : Nat} (v p : Fin h) (d : v ≠ p) :
    finishOn v p d 2 = countSlot h := by simp [finishOn]
@[simp] theorem finish_answer {h : Nat} (v p : Fin h) (d : v ≠ p) :
    finishOn v p d 3 = answerSlot h := by simp [finishOn]

theorem count_is_fresh (h : Nat) : countSlot h ∉ Set.range (keep (h:=h)) := by
  rintro ⟨i, e⟩
  have hh : i.val = h := congrArg Fin.val e
  omega
theorem answer_is_fresh (h : Nat) : answerSlot h ∉ Set.range (keep (h:=h)) := by
  rintro ⟨i, e⟩
  have hh : i.val = h + 1 := congrArg Fin.val e
  omega

#print axioms finishOn
#print axioms count_is_fresh
#print axioms answer_is_fresh
end SharpETH.Crosswalk.Layout

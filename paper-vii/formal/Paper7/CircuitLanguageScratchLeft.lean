import Paper7.CircuitLanguageScratchMoves
import Paper7.CircuitLanguageScratchSimulation

/-! Physically locate the first unmarked cell to the left of every
scratch interval. Tapes with shorter intervals wait there while
the other heads complete their scans. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch.Map
open FiniteControl WordSimulation.MultiTape ReductionLanguages

def leftHead (b : Store (Fin k)) (E : Extent k) (t : ℕ) (i : Fin k) :=
  max (E.left i-1) (b.head i-t)
def leftFrame (ex : Store (Fin 2)) (b : Store (Fin k)) (E : Extent k) (r : Fin q→Bool) (t : ℕ) :=
  framed ex (positioned b (leftHead b E t)) (flags E) left r
def leftDone (b : Store (Fin k)) (E : Extent k) (t : ℕ) :=
  ∀i,markBit (E.left i) (E.right i) (leftHead b E t i)=false

theorem left_step (D : Decider) (out : Fin D.k) (ex : Store (Fin 2)) (b : Store (Fin D.k)) (E : Extent D.k) (r : Fin D.q→Bool)
    (inside : ∀i,E.left i≤b.head i ∧ b.head i≤E.right i) (t : ℕ) (active : ¬leftDone b E t) :
    travel D out (leftFrame ex b E r t) (leftFrame ex b E r (t+1)) 1 := by
  let h:=leftHead b E t
  let B:=positioned b h
  let v:=scanned (joined ex B (flags E))
  let m i:=if v (mark i) 0 then (0:Fin 3) else 1
  have f : command D out left r v=some (event left r v idle ⟨m,fun _=>none⟩ noneMarks) := by
    change (if ∀i,v (mark i) 0=false then _ else _)=_
    rw [if_neg (show ¬∀i,v (mark i) 0=false from active)]
  have S:=moved D out ex B (flags E) left left r r idle ⟨m,fun _=>none⟩ noneMarks f
  have keep : update B.head (flags E) noneMarks=flags E := kept _ _
  have next : (fun i=>B.head i+displacement (m i))=leftHead b E (t+1) := by
    funext i
    have hi:=inside i
    change max _ _+displacement (if markBit (E.left i) (E.right i) (max _ _) then 0 else 1)=max _ _
    unfold markBit
    split <;> simp only [decide_eq_true_eq,not_and] at * <;> norm_num [displacement] <;> omega
  simpa only [still,move_only,keep,next,leftFrame,positioned] using S

theorem found_left (D : Decider) (out : Fin D.k) (ex : Store (Fin 2)) (b : Store (Fin D.k)) (E : Extent D.k) (r : Fin D.q→Bool)
    (o : Fin D.k→ℤ) (n : ℕ) (inside : ∀i,E.left i≤b.head i ∧ b.head i≤E.right i) (span : Span E o n) :
    ∃t≤2*n+2,travel D out (framed ex b (flags E) left r)
      (framed ex (positioned b E.left) (flags E) right r) t := by
  have terminal : leftDone b E (2*n+1) := by
    intro i;have hi:=inside i;have bound:=span i
    simp only [markBit,decide_eq_false_iff_not,leftHead,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    omega
  obtain ⟨t,price,done,path⟩:=first_stop D out (leftFrame ex b E r) (leftDone b E) (2*n+1) terminal
    (left_step D out ex b E r inside)
  let B:=positioned b (leftHead b E t)
  let v:=scanned (joined ex B (flags E))
  have f : command D out left r v=some (event right r v idle ⟨fun _=>2,fun _=>none⟩ noneMarks) := by
    change (if ∀i,v (mark i) 0=false then _ else _)=_
    rw [if_pos (show ∀i,v (mark i) 0=false from done)]
  have next:=moved D out ex B (flags E) left right r r idle ⟨fun _=>2,fun _=>none⟩ noneMarks f
  have keep : update B.head (flags E) noneMarks=flags E := kept _ _
  have dest : (fun i=>B.head i+displacement 2)=E.left := by
    funext i
    have absent:=done i;have hi:=inside i
    simp only [markBit,decide_eq_false_iff_not,leftHead] at absent
    change max _ _+displacement 2=_
    norm_num [displacement];omega
  have src : leftHead b E 0=b.head := by funext i;have hi:=inside i;simp [leftHead];omega
  have unc : positioned b b.head=b := rfl
  rw [show leftFrame ex b E r 0=framed ex b (flags E) left r by rw [leftFrame,src,unc]] at path
  have Q : travel D out (leftFrame ex b E r t) (framed ex (positioned b E.left) (flags E) right r) 1 := by
    simpa only [still,move_only,keep,dest,positioned] using next
  exact ⟨t+1,by omega,join path Q⟩

end Paper7.CircuitLanguages.Preparation.Scratch.Map
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.found_left

import Paper7.CircuitLanguageScratchLeft

/-! Sweep right from the discovered boundaries. Both bits of every
work cell and its visit mark are erased, including cells containing
zero data. Every tape is blank at the next invocation, whatever
symbols and head positions the preceding transducer left behind. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch.Map
open FiniteControl WordSimulation.MultiTape ReductionLanguages

def rightHead (E : Extent k) (t : ℕ) (i : Fin k) := min (E.right i+1) (E.left i+t)
def tailExtent (E : Extent k) (t : ℕ) : Extent k := ⟨rightHead E t,E.right⟩
def wiped (b : Store (Fin k)) (E : Extent k) (t : ℕ) : Store (Fin k) :=
  ⟨rightHead E t,fun i z h=>if z<rightHead E t i then false else b.tape i z h⟩
def rightFrame (ex : Store (Fin 2)) (b : Store (Fin k)) (E : Extent k) (r : Fin q→Bool) (t : ℕ) :=
  framed ex (wiped b E t) (flags (tailExtent E t)) right r
def rightDone (E : Extent k) (t : ℕ) := ∀i,E.right i<rightHead E t i
def blank (o : Fin k→ℤ) : Store (Fin k) := ⟨o,fun _ _ _=>false⟩
def fresh (ex : Store (Fin 2)) (o : Fin k→ℤ) (r : Fin q→Bool) :=
  framed ex (blank o) (fun _ _ _=>false) initial r

theorem right_edit (b : Store (Fin k)) (E : Extent k) (t : ℕ) :
    let h:=rightHead E t
    let live i:=decide (h i≤E.right i)
    let m i:=if live i then (2:Fin 3) else 1
    let erase i:=if live i then some (solid false) else none
    change (wiped b E t) ⟨m,erase⟩=wiped b E (t+1) ∧
      update h (flags (tailExtent E t)) erase=flags (tailExtent E (t+1)) := by
  dsimp only
  have pos (i : Fin k) : rightHead E (t+1) i=if rightHead E t i≤E.right i then rightHead E t i+1 else rightHead E t i := by
    simp only [rightHead,Nat.cast_add,Nat.cast_one]
    split <;> omega
  constructor
  · unfold change wiped
    congr 1
    · funext i
      rw [pos]
      by_cases h : rightHead E t i≤E.right i <;> simp [h,displacement]
    · funext i z g
      simp only [update,pos,decide_eq_true_eq]
      by_cases live : rightHead E t i≤E.right i
      · rw [if_pos live,if_pos live]
        by_cases hit : z=rightHead E t i
        · rw [if_pos hit]
          change false=if z<rightHead E t i+1 then false else _
          rw [if_pos (by omega : z<rightHead E t i+1)]
        · rw [if_neg hit]
          by_cases pre : z<rightHead E t i
          · rw [if_pos pre,if_pos (by omega)]
          · rw [if_neg pre,if_neg (by omega)]
      · rw [if_neg live,if_neg live]
        by_cases hit : z=rightHead E t i
        · subst z;rw [if_pos rfl];rfl
        · rw [if_neg hit]
  · funext i z g
    simp only [update,flags,tailExtent,pos,markBit,decide_eq_true_eq]
    by_cases live : rightHead E t i≤E.right i
    · rw [if_pos live,if_pos live]
      by_cases hit : z=rightHead E t i
      · rw [if_pos hit]
        change false=decide (rightHead E t i+1≤z ∧ z≤E.right i)
        rw [decide_eq_false (by omega : ¬(rightHead E t i+1≤z ∧ z≤E.right i))]
      · rw [if_neg hit]
        apply decide_eq_decide.mpr;omega
    · rw [if_neg live,if_neg live]
      by_cases hit : z=rightHead E t i
      · subst z;rw [if_pos rfl];rfl
      · rw [if_neg hit]

theorem right_step (D : Decider) (out : Fin D.k) (ex : Store (Fin 2)) (b : Store (Fin D.k)) (E : Extent D.k) (r : Fin D.q→Bool)
    (t : ℕ) (active : ¬rightDone E t) :
    travel D out (rightFrame ex b E r t) (rightFrame ex b E r (t+1)) 1 := by
  let B:=wiped b E t
  let v:=scanned (joined ex B (flags (tailExtent E t)))
  let live i:=decide (rightHead E t i≤E.right i)
  let motion i:=if live i then (2:Fin 3) else 1
  let erase i:=if live i then some (solid false) else none
  have sample i : v (mark i) 0=live i := by change decide (rightHead E t i≤rightHead E t i ∧ rightHead E t i≤E.right i)=_;simp [live]
  have neq : ¬∀i,v (mark i) 0=false := by simpa only [sample,live,decide_eq_false_iff_not,not_le,rightDone] using active
  have f : command D out right r v=some (event right r v idle ⟨motion,erase⟩ erase) := by
    change (if ∀i,v (mark i) 0=false then _ else _)=_
    rw [if_neg neq]
    simp only [sample,motion,erase]
  have S:=moved D out ex B _ right right r r idle ⟨motion,erase⟩ erase f
  obtain ⟨done,clean⟩:=right_edit b E t
  have cleaned_ : update B.head (flags (tailExtent E t)) erase=flags (tailExtent E (t+1)) := clean
  rw [still,cleaned_] at S
  change change B ⟨motion,erase⟩=wiped b E (t+1) at done
  rw [done] at S
  exact S

theorem cleaned (D : Decider) (out : Fin D.k) (ex : Store (Fin 2)) (b : Store (Fin D.k)) (E : Extent D.k) (r : Fin D.q→Bool)
    (o : Fin D.k→ℤ) (n : ℕ) (cov : Covers b E) (span : Span E o n) :
    ∃t≤4*n+4,travel D out (framed ex b (flags E) left r) (fresh ex (fun i=>E.right i+1) r) t := by
  obtain ⟨u,lu,L⟩:=found_left D out ex b E r o n cov.1 span
  have valid (i) : E.left i≤E.right i := (cov.1 i).1.trans (cov.1 i).2
  have beginH : rightHead E 0=E.left := by funext i;have h:=valid i;simp [rightHead];omega
  have beginData : wiped b E 0=positioned b E.left := by
    simp only [wiped,positioned,beginH]
    congr 1;funext i z g
    split
    · next h=>exact (cov.2 i z g (Or.inl h)).symm
    · rfl
  have beginMarks : tailExtent E 0=E := by simp [tailExtent,beginH]
  have final : rightDone E (2*n+1) := by
    intro i;have h:=span i
    simp only [rightHead,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one];omega
  obtain ⟨t,lt,done,path⟩:=first_stop D out (rightFrame ex b E r) (rightDone E) (2*n+1) final (right_step D out ex b E r)
  rw [show rightFrame ex b E r 0=framed ex (positioned b E.left) (flags E) right r by rw [rightFrame,beginData,beginMarks]] at path
  have endH : rightHead E t=fun i=>E.right i+1 := by funext i;have h:=done i;unfold rightHead at *;omega
  have endData : wiped b E t=blank (fun i=>E.right i+1) := by
    simp only [wiped,blank,endH]
    congr 1;funext i z g
    split
    · rfl
    · next h=>exact cov.2 i z g (Or.inr (by omega))
  have endMarks : flags (tailExtent E t)=fun _ _ _=>false := by
    funext i z g;simp [flags,tailExtent,endH,markBit];omega
  let B:=wiped b E t
  let v:=scanned (joined ex B (flags (tailExtent E t)))
  have absent : ∀i,v (mark i) 0=false := by intro i;change flags (tailExtent E t) i _ 0=false;rw [endMarks]
  have f : command D out right r v=some (event initial r v idle idle noneMarks) := by
    change (if ∀i,v (mark i) 0=false then _ else _)=_
    rw [if_pos absent]
  have last:=moved D out ex B _ right initial r r idle idle noneMarks f
  have keep : update B.head (flags (tailExtent E t)) noneMarks=flags (tailExtent E t) := kept _ _
  have Q : travel D out (rightFrame ex b E r t) (fresh ex (fun i=>E.right i+1) r) 1 := by
    rw [still,still,keep] at last
    simpa only [rightFrame,B,fresh,endData,endMarks] using last
  exact ⟨u+(t+1),by omega,join L (join path Q)⟩

end Paper7.CircuitLanguages.Preparation.Scratch.Map
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.cleaned

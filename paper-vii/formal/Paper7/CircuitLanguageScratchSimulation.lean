import Paper7.CircuitLanguageScratchProgram

/-! Two real transitions execute one original finite-table
transition and mark the arrival cells. The caller charges the
earliest halt; unused tape cells retain their initial blank values. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch.Map
open FiniteControl WordSimulation.MultiTape ReductionLanguages

def Span (E : Extent k) (origin : Fin k→ℤ) (n : ℕ) : Prop :=
  ∀i,origin i-(n:ℤ)≤E.left i ∧ E.right i≤origin i+n

theorem live (D : Decider) (out : Fin D.k) (ex : Store (Fin 2)) (C : Config D.q D.k 2) (E : Extent D.k)
    (a : Action D.q D.k 2) (op : D.machine.table[code (WordSimulation.MultiTape.read C)]=some a) :
    travel D out (framed ex (memory C) (flags E) compute C.register)
      (framed ex (memory (applyAction a C)) (flags E) land a.register) 1 := by
  let w : Changes (Fin D.k):=⟨a.move,fun i=>some (a.write i)⟩
  let m:=joined ex (memory C) (flags E)
  have e : command D out compute C.register (scanned m)=some (event land a.register (scanned m) idle w noneMarks) := by
    change (match D.machine.table[code (WordSimulation.MultiTape.read C)] with
      | none=>_ | some a=>_)=_
    rw [op]
  have S:=FiniteControl.one (layout D.k) (command D out) (s:=framed ex (memory C) (flags E) compute C.register) e
  have keep : update (memory C).head (flags E) noneMarks=flags E := kept _ _
  simpa only [framed,m,updated,still,keep] using S

theorem landed (D : Decider) (out : Fin D.k) (ex : Store (Fin 2)) (C : Config D.q D.k 2) (E : Extent D.k)
    (near : ∀i,E.left i-1≤C.head i ∧ C.head i≤E.right i+1) :
    travel D out (framed ex (memory C) (flags E) land C.register)
      (framed ex (memory C) (flags (expand E C.head)) compute C.register) 1 := by
  let m:=joined ex (memory C) (flags E)
  have e : command D out land C.register (scanned m)=some (event compute C.register (scanned m) idle idle (allMarks true)) := rfl
  have S:=FiniteControl.one (layout D.k) (command D out) (s:=framed ex (memory C) (flags E) land C.register) e
  have seen : update (memory C).head (flags E) (allMarks true)=flags (expand E C.head) := visit (memory C) E near
  simpa only [framed,m,updated,still,seen] using S

theorem deliver (D : Decider) (out : Fin D.k) (ex : Store (Fin 2)) (C : Config D.q D.k 2) (E : Extent D.k)
    (halt : D.stopped C) : travel D out (framed ex (memory C) (flags E) compute C.register)
      (framed ex (memory C) (flags E) emit C.register) 1 := by
  let m:=joined ex (memory C) (flags E)
  have e : command D out compute C.register (scanned m)=some (event emit C.register (scanned m) idle idle noneMarks) := by
    change (match D.machine.table[code (WordSimulation.MultiTape.read C)] with | none=>_ | some a=>_)=_
    rw [show D.machine.table[code (WordSimulation.MultiTape.read C)]=none from halt]
  have S:=FiniteControl.one (layout D.k) (command D out) (s:=framed ex (memory C) (flags E) compute C.register) e
  have keep : update (memory C).head (flags E) noneMarks=flags E := kept _ _
  simpa only [framed,m,updated,still,keep] using S

theorem span_next (E : Extent k) (h o : Fin k→ℤ) (n : ℕ) (S : Span E o n)
    (b : ∀i,E.left i-1≤h i ∧ h i≤E.right i+1) : Span (expand E h) o (n+1) := by
  intro i;have old:=S i;have near:=b i
  simp only [expand,le_min_iff,max_le_iff,Nat.cast_add,Nat.cast_one];omega

theorem trace (D : Decider) (out : Fin D.k) (ex : Store (Fin 2)) (C : Config D.q D.k 2)
    (E : Extent D.k) (o : Fin D.k→ℤ) (n t : ℕ) (cov : Covers (memory C) E) (S : Span E o n)
    (active : ∀j<t,D.machine.table[code (WordSimulation.MultiTape.read (run D.machine C j))]≠none) :
    let T:=run D.machine C t
    ∃F : Extent D.k,Covers (memory T) F ∧ Span F o (n+t) ∧
      travel D out (framed ex (memory C) (flags E) compute C.register)
        (framed ex (memory T) (flags F) compute T.register) (2*t) := by
  induction t with
  | zero=>exact ⟨E,cov,S,rfl⟩
  | succ t ih=>
    let z:=run D.machine C t
    obtain ⟨F,cf,sf,past⟩:=ih (fun j hj=>active j (by omega))
    obtain ⟨a,op⟩:=Option.ne_none_iff_exists'.mp (active t (by omega))
    have next : run D.machine C (t+1)=applyAction a z := by
      change applyAction (result D.machine (code (WordSimulation.MultiTape.read z))) z=_
      unfold result;rw [op];rfl
    rw [next]
    have close:=head_near cf a
    have path:=join past (join (live D out ex z F a op) (landed D out ex (applyAction a z) F close))
    exact ⟨_,covered cf a,span_next F _ o (n+t) sf close,by simpa only [Nat.mul_succ] using path⟩

end Paper7.CircuitLanguages.Preparation.Scratch.Map
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.trace

import Paper7.CircuitLanguageScratchMap
import Paper7.CircuitBlocksLocalExtractSpace

/-! The marked scratch region tracks exactly the physical extrema of
the real input and the visited heads. Thus a long computation confined
to a small interval incurs only its actual space in the clearing pass. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch.Map
open FiniteControl WordSimulation.MultiTape ReductionLanguages
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay
namespace FixedOrigin

def trail (D:Decider) (C:Config D.q D.k 2) (E:Extent D.k):ℕ→Extent D.k
  | 0=>E
  | t+1=>expand (trail D C E t) (run D.machine C (t+1)).head

theorem advanced (D:Decider) (C:Config D.q D.k 2) (t:ℕ) (a:Action D.q D.k 2)
    (op:D.machine.table[code (WordSimulation.MultiTape.read (run D.machine C t))]=some a):
    run D.machine C (t+1)=applyAction a (run D.machine C t):=by
  change applyAction (result D.machine _) _=_
  unfold result;rw [op];rfl

theorem walked (D:Decider) (out:Fin D.k) (ex:Store (Fin 2)) (C:Config D.q D.k 2)
    (E:Extent D.k) (cov:Covers (memory C) E) (t:ℕ)
    (active:∀j<t,D.machine.table[code (WordSimulation.MultiTape.read (run D.machine C j))]≠none):
    let T:=run D.machine C t
    Covers (memory T) (trail D C E t) ∧
      travel D out (framed ex (memory C) (flags E) compute C.register)
        (framed ex (memory T) (flags (trail D C E t)) compute T.register) (2*t):=by
  induction t with
  | zero=>exact ⟨cov,rfl⟩
  | succ t ih=>
    let S:=run D.machine C t
    let F:=trail D C E t
    obtain ⟨cf,past⟩:=ih (fun j hj=>active j (by omega))
    obtain ⟨a,op⟩:=Option.ne_none_iff_exists'.mp (active t (by omega))
    have next:=advanced D C t a op
    dsimp only;rw [trail,next]
    have path:=join past (join (live D out ex S F a op) (landed D out ex (applyAction a S) F (head_near cf a)))
    exact ⟨covered cf a,by simpa only [Nat.mul_succ] using path⟩

theorem span (D:Decider) (C:Config D.q D.k 2) (E:Extent D.k) (t W:ℕ)
    (base:Span E (fun _=>0) W) (vis:Contained D.machine C t W):
    Span (trail D C E t) (fun _=>0) W:=by
  induction t with
  | zero=>exact base
  | succ t ih=>
    have past:=ih (fun j hj i=>vis j (by omega) i)
    intro i
    have old:=past i;have now:=vis (t+1) le_rfl i
    change 0-(W:ℤ)≤min _ _ ∧ max _ _≤0+(W:ℤ)
    exact ⟨le_min old.1 (by omega),max_le old.2 (by omega)⟩

theorem right_grows (D:Decider) (C:Config D.q D.k 2) (E:Extent D.k) (t:ℕ) (i:Fin D.k):
    E.right i≤(trail D C E t).right i:=by
  induction t with
  | zero=>exact le_rfl
  | succ t ih=>exact ih.trans (le_max_left ..)

def Bound (h:Fin k→ℤ) (W:ℕ):Prop:=∀i,-(W:ℤ)≤h i ∧ h i≤(W:ℤ)

theorem framed_heads (ex:Store (Fin 2)) (C:Config q k 2) (m:Marks k) (pc:Pc) (r:Fin q→Bool) (W:ℕ)
    (outer:Bound ex.head W) (inner:Bound C.head W):
    Bound (placed (layout k) (framed ex (memory C) m pc r)).head W:=by
  intro i
  obtain ⟨i,rfl⟩:=(layout k).surjective i
  change -(W:ℤ)≤(joined ex (memory C) m).head ((layout k).symm (layout k i)) ∧
    (joined ex (memory C) m).head ((layout k).symm (layout k i))≤(W:ℤ)
  rw [Equiv.symm_apply_apply]
  rcases i with i|i
  · exact outer i
  · rcases i with i|i <;> exact inner i

theorem in_window (D:Decider) (out:Fin D.k) (ex:Store (Fin 2)) (C:Config D.q D.k 2)
    (E:Extent D.k) (cov:Covers (memory C) E) (t W:ℕ)
    (active:∀j<t,D.machine.table[code (WordSimulation.MultiTape.read (run D.machine C j))]≠none)
    (outer:Bound ex.head W) (vis:Contained D.machine C t W):
    Contained (device D out).machine (placed (layout D.k) (framed ex (memory C) (flags E) compute C.register))
      (2*t) W:=by
  intro v hv i
  let j:=v/2
  have cut:j≤t:=by dsimp [j];omega
  have path:=(walked D out ex C E cov j (fun d hd=>active d (hd.trans_le cut))).2
  unfold travel at path
  by_cases even:v=2*j
  · rw [even,path]
    exact framed_heads ex _ _ _ _ W outer (vis j cut) i
  · have odd:v=2*j+1:=by dsimp [j] at *;omega
    have before:j<t:=by omega
    obtain ⟨a,op⟩:=Option.ne_none_iff_exists'.mp (active j before)
    have step_:=live D out ex (run D.machine C j) (trail D C E j) a op
    rw [odd,Sequential.run_add,path,show run _ _ 1=_ from step_]
    apply framed_heads ex _ _ _ _ W outer _ i
    rw [←advanced D C j a op]
    exact vis (j+1) (by omega)

end FixedOrigin
end Paper7.CircuitLanguages.Preparation.Scratch.Map
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.FixedOrigin.in_window

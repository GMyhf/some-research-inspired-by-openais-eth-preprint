import Paper7.WordMultiTapeRowRelocation
import Paper7.WordMultiTapeRowTemplate

/-! Move a uniformly printed row program into a fresh suffix on the
same Boolean memory. The prefix and all relative-address observations
are preserved, also for overwritten mutable destinations. -/
namespace Paper7.CircuitLanguages.Preparation.ResiduePlacement
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def shift : {k : ℕ}→Family k→Term k→Family k
  | _,.empty,_=>.empty
  | _,.gate a b d t,p=>.gate (p.plus a) (p.plus b) (p.plus d) t
  | _,.seq a b,p=>.seq (shift a p) (shift b p)
  | _,.each n f,p=>.each n (shift f p.up)
  | _,.branch a b l r,p=>.branch a b (shift l p) (shift r p)
  | _,.local_ n f,p=>.local_ n (shift f p.up)

theorem shifted (F : Family k) (p : Term k) (v : Fin k→ℕ) :
    (shift F p).rows v=(F.rows v).map (relocate (p.eval v+·)):=by
  induction F with
  | empty=>rfl
  | gate a b d t=>rfl
  | seq a b ha hb=>simp only [shift,Family.rows,ha,hb,List.map_append]
  | each n f ih=>simp only [shift,Family.rows,ih,Term.lifted,List.map_flatMap]
  | branch a b l r hl hr=>simp only [shift,Family.rows];split <;> first | apply hl | apply hr
  | local_ n f ih=>simp only [shift,Family.rows,ih,Term.lifted]

def suffix (p : ℕ) (m : ℤ→Bool) (i : ℤ):=m ((p:ℤ)+i)
theorem computed (F : Family k) (p : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) :
    let m':=rows 0 m ((shift F p).rows v)
    (∀i : ℕ,m' (p.eval v+i:ℕ)=rows 0 (suffix (p.eval v) m) (F.rows v) i) ∧
    (∀i : ℕ,i<p.eval v → m' i=m i):=by
  rw [shifted];dsimp only
  constructor
  · apply relocated
    · intro j;change m ((p.eval v+j:ℕ):ℤ)=m ((p.eval v:ℤ)+j);rw [Nat.cast_add]
    · intro _ _ _ e;exact Nat.add_left_cancel e
  · apply unchanged
    intro r mem;obtain ⟨s,_,rfl⟩:=List.mem_map.mp mem;change p.eval v≤p.eval v+s.dst;omega

end Paper7.CircuitLanguages.Preparation.ResiduePlacement
#print axioms Paper7.CircuitLanguages.Preparation.ResiduePlacement.computed

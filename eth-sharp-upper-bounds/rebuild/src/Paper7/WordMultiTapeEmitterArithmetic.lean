import Paper7.WordMultiTapeEmitterValues
import Paper7.WordMultiTapeCounterProducts

/-! Fixed literal, unary addition and rectangular indexing as actual
head movements. Operands may alias each other. Fresh result and copy
heads are guaranteed by the surrounding allocation. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter

theorem add_index (s : Store Z K) (w : Space K (3+d)) (p : Fin k→Fin K) (i : Fin k) (u j : ℕ)
    (outer : Before p w) (clean : Clear s w) :
    Does (copyAdd (p i) (indexPos w) (tempPos w)) (frame s w u j []) (7*s.reg (p i)+2)
      (frame s w u (j+s.reg (p i)) []) :=by
  have real:=copied (frame s w u j []) (p i) (indexPos w) (tempPos w) (Below outer i _) (Below outer i _)
    (separate w).2.2 (frame_temp _ _ _ _ _ clean)
  simpa only [at_old _ _ _ _ _ _ outer,frame_index,frame_set_index] using real

def literal (n : ℕ) : Scalar k where
  value:=fun _=>n;size:=.fixed n;fee:=.fixed (n+1);stmt:=fun _ w=>advance (indexPos w) n
  limit:=fun _ _ _=>le_rfl
  run:=by
    intro Z K d p w s N outer clean h
    have real:=advanced (frame s w 0 0 []) (indexPos w) n
    rw [frame_index,Nat.zero_add,frame_set_index,blank_frame _ _ clean] at real
    exact ⟨_,le_rfl,real⟩

def sum (i j : Fin k) : Scalar k where
  value:=fun v=>v i+v j;size:=.add .input .input;fee:=.add (.mul (.fixed 14) .input) (.fixed 4)
  stmt:=fun p w=>.seq (copyAdd (p i) (indexPos w) (tempPos w)) (copyAdd (p j) (indexPos w) (tempPos w))
  limit:=fun _ _ h=>Nat.add_le_add (h i) (h j)
  run:=by
    intro Z K d p w s N outer clean h
    have start_:=add_index s w p i 0 0 outer clean
    rw [blank_frame _ _ clean,Nat.zero_add] at start_
    have end_:=add_index s w p j 0 (s.reg (p i)) outer clean
    refine ⟨_,?_,Does.seq start_ end_⟩
    change 7*s.reg (p i)+2+(7*s.reg (p j)+2)≤14*N+4
    have:=h i;have:=h j;omega

def shift (i : Fin k) (c : ℕ) : Scalar k where
  value:=fun v=>v i+c;size:=.add .input (.fixed c);fee:=.add (.mul (.fixed 7) .input) (.fixed (c+3))
  stmt:=fun p w=>.seq (copyAdd (p i) (indexPos w) (tempPos w)) (advance (indexPos w) c)
  limit:=fun _ _ h=>Nat.add_le_add_right (h i) c
  run:=by
    intro Z K d p w s N outer clean h
    have start_:=add_index s w p i 0 0 outer clean
    rw [blank_frame _ _ clean,Nat.zero_add] at start_
    have end_:=advanced (frame s w 0 (s.reg (p i)) []) (indexPos w) c
    rw [frame_index,frame_set_index] at end_
    refine ⟨_,?_,Does.seq start_ end_⟩
    change 7*s.reg (p i)+2+(c+1)≤7*N+(c+3)
    have:=h i;omega

def stride (n a : Fin k) : Scalar k where
  value:=fun v=>v n*(v a+1)
  size:=.mul .input (.add .input (.fixed 1))
  fee:=.add (.add (.mul (.fixed 7) .input) (.fixed 2)) (.add (.mul (.add (.mul (.fixed 7) .input) (.fixed 5)) .input) (.fixed 1))
  stmt:=fun p w=>productAdd (p n) (p a) (indexPos w) (countPos w) (tempPos w)
  limit:=fun _ _ h=>Nat.mul_le_mul (h n) (Nat.add_le_add_right (h a) 1)
  run:=by
    intro Z K d p w s N outer clean h
    have real:=multiplied (frame s w 0 0 []) (p n) (p a) (indexPos w) (countPos w) (tempPos w)
      (Below outer n _) (Below outer n _) (separate w).2.1 (Below outer a _) (Below outer a _) (Below outer a _)
      (separate w).2.2 (Ne.symm (separate w).1) (frame_count ..) (frame_temp _ _ _ _ _ clean)
    rw [at_old _ _ _ _ _ _ outer,at_old _ _ _ _ _ _ outer,frame_index,Nat.zero_add,frame_set_index,blank_frame _ _ clean] at real
    refine ⟨_,?_,real⟩
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 7 (h n)) 2)
      (Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 7 (h a)) 5) (h n)) 1)

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.stride

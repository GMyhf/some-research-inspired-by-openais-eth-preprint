import Paper7.NativeBinaryArithmeticCall
import Paper7.NativeBinaryCopy
import Paper7.NativeFamilyAddressBounds

/-! An integer-register instruction is lowered to physical bit rows.
Scratch begins after the whole counted bank; in-place updates are
valid even when the sources coincide with the destination. -/
namespace Paper7.NativeHermiteMachine
open NativeBinary FinitePrecision WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def operation (op:Fin 16) {R:Type} [Ring R] (x y:R):R:=if op=0 then x+y else if op=1 then x-y else x*y
def result (op:Fin 16) (w d:ℕ):ℕ:=if op=0 then d else if op=1 then d+2*w else productAt w d
def resultT (op:Fin 16) (w d:Term k):Term k:=if op=0 then d else if op=1 then d.plus ((Term.constant 2).times w) else productTerm w d
def writeOp (w B:ℕ) (r:Row):List Row:=
  let d:=w*B
  arithmeticRows w (w*r.first) (w*r.second) d (arithmeticEnd w d)++copyRows w (result r.lut w d) (w*r.dst)
def writeT (w B x y target:Term k) (op:Fin 16):Family k:=
  let d:=w.times B
  .seq (arithmeticTemplate w (w.times x) (w.times y) d (arithmeticEndTerm w d))
    (copyTemplate w (resultT op w d) (w.times target))

theorem result_at (op:Fin 16) (w d:Term k) (v:Fin k→ℕ):(resultT op w d).eval v=result op (w.eval v) (d.eval v):=by
  unfold resultT result;split
  · rfl
  · split
    · simp only [Term.plus,Term.eval,Bin.eval,Term.times_value]
    · exact product_term .. 

theorem written (w B x y target:Term k) (op:Fin 16) (v:Fin k→ℕ):
    (writeT w B x y target op).rows v=writeOp (w.eval v) (B.eval v) ⟨x.eval v,y.eval v,target.eval v,op⟩:=by
  simp only [writeT,Family.rows,arithmetic_template,copy_template,result_at,arithmetic_end_term,Term.times_value,writeOp]

def State (w B:ℕ) (m:ℤ→Bool) (s:ℕ→ℤ):Prop:=∀i<B,view m (w*i) w=encode w (s i:Word w)
def assign (r:Row) (s:ℕ→ℤ) (j:ℕ):ℤ:=if j=r.dst then operation r.lut (s r.first) (s r.second) else s j

theorem before (w i j:ℕ) (h:i<j):w*i+w≤w*j:=by simpa only [Nat.mul_succ] using Nat.mul_le_mul_left w h

theorem executed (w B:ℕ) (r:Row) (m:ℤ→Bool) (s:ℕ→ℤ) (old:State w B m s)
    (x:r.first<B) (y:r.second<B) (d:r.dst<B):State w B (rows 0 m (writeOp w B r)) (assign r s):=by
  let S:=w*B;let R:=result r.lut w S
  let u:=rows 0 m (arithmeticRows w (w*r.first) (w*r.second) S (arithmeticEnd w S))
  have oldU (j:ℕ) (hj:j<S):u j=m j:=arithmetic_old w _ _ _ _ m (before _ _ _ x) (before _ _ _ y) le_rfl j hj
  have out:=arithmetic_value w _ _ _ _ m (s r.first:Word w) (s r.second:Word w) (before _ _ _ x) (before _ _ _ y) le_rfl (old _ x) (old _ y)
  have val:view u R w=encode w ((operation r.lut (s r.first) (s r.second):ℤ):Word w):=by
    dsimp only [R,result,operation];split
    · rw [Int.cast_add];exact out.1
    · split
      · rw [Int.cast_sub];exact out.2.1
      · rw [Int.cast_mul];exact out.2.2
  have room:S≤R:=by
    dsimp only [R,result]
    split
    · exact le_rfl
    · split
      · exact Nat.le_add_right ..
      · exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have fresh:=copy_value w R (w*r.dst) u (Or.inr ((before _ _ _ d).trans room))
  intro i hi
  change view (rows 0 m (_++_)) (w*i) w=_
  rw [rows_append];change view (rows 0 u (copyRows w R (w*r.dst))) (w*i) w=_
  by_cases same:i=r.dst
  · subst i;rw [assign,if_pos rfl];exact fresh.trans val
  · rw [assign,if_neg same]
    apply (view_congr _ u _ _ ?_).trans ((below_view m u S _ w oldU (before _ _ _ hi)).trans (old i hi))
    intro j inside
    have disj:w*i+j<w*r.dst ∨ w*r.dst+w≤w*i+j:=by
      rcases lt_or_gt_of_ne same with lt|gt
      · exact Or.inl ((Nat.add_lt_add_left inside _).trans_le (before _ _ _ lt))
      · exact Or.inr ((before _ _ _ gt).trans (Nat.le_add_right ..))
    exact copy_other w R (w*r.dst) _ u disj
end Paper7.NativeHermiteMachine
#print axioms Paper7.NativeHermiteMachine.executed

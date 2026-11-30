import Paper7.NormalBarrierQuotientWalshStage
import Paper7.WordMultiTapeComposition

/-! Reusable physical copying of a fixed-width, marked table. Two tapes
receive the selected input and the third is cleared in the same sweep. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Banks
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming

inductive Phase | write | rewind | finished

def ctrl : Alphabet Phase 2 where
  put | .write => ![false,false] | .rewind => ![true,false] | .finished => ![false,true]
  get v := if v 1 then .finished else if v 0 then .rewind else .write
  exact s := by cases s <;> rfl

structure Order where
  phase : Phase
  dir : Fin 3
  data : Fin 3 → Digit

def distribute (d : Digit) (i : Fin 3) : Digit := if i = 2 then none else d
def rule (src : Fin 3) (s : Phase) (ds : Fin 3 → Digit) : Option Order :=
  match s with
  | .write => if (ds src).isSome then some ⟨.write,2,distribute (ds src)⟩
      else some ⟨.rewind,0,ds⟩
  | .rewind => if (ds 0).isSome then some ⟨.rewind,0,ds⟩ else some ⟨.finished,2,ds⟩
  | .finished => none

def action (p : Order) : Action 2 3 4 :=
  ⟨ctrl.put p.phase,fun i => symbol.put (p.data i),fun _ => p.dir⟩
def planner (src : Fin 3) (v : Query 2 3 4 → Bool) :=
  (rule src (ctrl.get (v ∘ Sum.inl)) (fun i => symbol.get (fun j => v (.inr (i,j))))).map action
def machine_ (src : Fin 3) : Machine 2 3 4 :=
  ⟨Vector.ofFn (fun i => planner src (decodeKey i))⟩
abbrev Files := Fin 3 → ℤ → Digit
def frame (s : Phase) (p : ℤ) (fs : Files) : Config 2 3 4 :=
  ⟨ctrl.put s,fun _ => p,fun i z => symbol.put (fs i z)⟩
def ins (fs : Files) (p : ℤ) (ds : Fin 3 → Digit) : Files :=
  fun i z => if z = p then ds i else fs i z

theorem table (src : Fin 3) (s : Phase) (p : ℤ) (fs : Files) :
    (machine_ src).table[code (read (frame s p fs))] =
      (rule src s (fun i => fs i p)).map action := by
  change (Vector.ofFn _)[(code (read (frame s p fs))).val] = _
  rw [Vector.getElem_ofFn,decode_code]
  change (rule src (ctrl.get (ctrl.put s)) (fun i => symbol.get (symbol.put (fs i p)))).map action = _
  simp only [Alphabet.exact]

theorem one (src : Fin 3) (s : Phase) (p : ℤ) (fs : Files) (o : Order)
    (hit : rule src s (fun i => fs i p) = some o) :
    step (machine_ src) (frame s p fs) =
      frame o.phase (p+displacement o.dir) (ins fs p o.data) := by
  unfold step result
  rw [table,hit]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,rfl,?_⟩
  funext i z k
  change (if z = p then symbol.put (o.data i) k else symbol.put (fs i z) k) =
    symbol.put (if z=p then o.data i else fs i z) k
  split <;> rfl

theorem held (fs : Files) (p : ℤ) : ins fs p (fun i => fs i p) = fs := by
  funext i z
  by_cases h : z=p <;> simp [ins,h]

def onTape (fs : Fin 3 → List Digit) : Files := fun i => sym none (fs i)
def filled (ds : List Digit) : Files := fun i z => distribute (sym none ds z) i
def writing (fs : Fin 3 → List Digit) (src : Fin 3) (j : ℕ) : Files :=
  fun i z => if 0 ≤ z ∧ z < j then filled (fs src) i z else onTape fs i z

theorem next_cell (fs : Fin 3 → List Digit) (src : Fin 3) (j : ℕ) :
    ins (writing fs src j) j (distribute (sym none (fs src) j)) = writing fs src (j+1) := by
  funext i z
  by_cases same : z=(j:ℤ)
  · subst z; simp [ins,writing,filled]
  · have eq_ : (0 ≤ z ∧ z < (j+1:ℕ)) ↔ (0 ≤ z ∧ z < j) := by omega
    simp only [ins,if_neg same,writing,eq_]

theorem copies (fs : Fin 3 → List Digit) (src : Fin 3) (j : ℕ) (h : j ≤ (fs src).length)
    (occupied : ∀ d ∈ fs src, d.isSome = true) :
    run (machine_ src) (frame .write 0 (onTape fs)) j =
      frame .write j (writing fs src j) := by
  induction j with
  | zero =>
    have eq_ : writing fs src 0 = onTape fs := by
      funext i z
      simp only [writing,Nat.cast_zero]
      rw [if_neg (by omega)]
    rw [eq_]; rfl
  | succ j ih =>
    have hj : j < (fs src).length := h
    have read_ : writing fs src j src j = sym none (fs src) j := by simp [writing,onTape]
    have live : (sym none (fs src) j).isSome = true := by simpa [sym,hj] using occupied _ (List.getElem_mem hj)
    let o : Order := ⟨.write,2,distribute (sym none (fs src) j)⟩
    have h₁ : rule src .write (fun i => writing fs src j i j) = some o := by simp [rule,read_,live,o]
    rw [run,ih (by omega),one src .write _ _ o h₁]
    have eqpos : (j:ℤ)+displacement 2=(j+1:ℕ) := by simp [displacement]
    exact congrArg₂ (frame .write) eqpos (next_cell fs src j)

theorem all_written (fs : Fin 3 → List Digit) (src : Fin 3)
    (short : ∀ i, (fs i).length ≤ (fs src).length) :
    writing fs src (fs src).length = filled (fs src) := by
  funext i z
  by_cases yes : 0 ≤ z ∧ z < (fs src).length
  · simp [writing,yes]
  · rw [writing,if_neg yes]
    by_cases neg : z < 0
    · simp [onTape,filled,sym,neg,distribute]
    · have past : (fs src).length ≤ z.toNat := by omega
      have small := (short i).trans past
      simp [onTape,filled,sym,neg,List.getElem?_eq_none past,List.getElem?_eq_none small,distribute]

theorem rewind (src : Fin 3) (fs : Files) (n : ℕ) (p : ℤ)
    (live : ∀ i < n, (fs 0 (p-i)).isSome = true) :
    run (machine_ src) (frame .rewind p fs) n = frame .rewind (p-n) fs := by
  induction n generalizing p with
  | zero => simp [run]
  | succ n ih =>
    have head_ : (fs 0 p).isSome = true := by simpa using live 0 (Nat.zero_lt_succ _)
    let o : Order := ⟨.rewind,0,fun i => fs i p⟩
    have step_ := one src .rewind p fs o (by simp [o,rule,head_])
    change step _ _ = frame .rewind (p+displacement 0) (ins fs p (fun i => fs i p)) at step_
    rw [held] at step_
    rw [show n+1=1+n by omega,Sequential.run_add]
    change run (machine_ src) (step (machine_ src) (frame .rewind p fs)) n = _
    rw [step_]
    have disp : p+displacement 0=p-1 := by simp [displacement,sub_eq_add_neg]
    rw [disp,ih (p-1) (by
      intro i hi
      have pos : p-1-i = p-(i+1:ℕ) := by push_cast; ring
      rw [pos]
      exact live (i+1) (by omega))]
    congr 1
    omega

theorem physical (fs : Fin 3 → List Digit) (src : Fin 3)
    (short : ∀ i, (fs i).length ≤ (fs src).length)
    (occupied : ∀ d ∈ fs src, d.isSome = true) :
    let n := (fs src).length
    let entering := frame .write 0 (onTape fs)
    let exit_ := frame .finished 0 (filled (fs src))
    run (machine_ src) entering (2*n+2) = exit_ ∧ (machine_ src).table[code (read exit_)] = none := by
  let bs := fs src
  let n := bs.length
  let F := filled bs
  have forward := copies fs src n le_rfl occupied
  rw [all_written fs src short] at forward
  have empty : F src n = none := by simp [F,filled,distribute,sym,n]
  let o : Order := ⟨.rewind,0,fun i => F i n⟩
  have turn := one src .write (n:ℤ) F o (by simp [o,rule,empty])
  change step _ _ = frame .rewind ((n:ℤ)+displacement 0) (ins F n (fun i => F i n)) at turn
  rw [held] at turn
  have back := rewind src F n ((n:ℤ)-1) (by
    intro i hi
    let j : ℕ := n-1-i
    have within : j < bs.length := by dsimp [j,n] at *; omega
    have pos : (n:ℤ)-1-i = (j:ℤ) := by dsimp [j]; omega
    rw [pos]
    change (sym none bs j).isSome = true
    simpa [sym,within] using occupied _ (List.getElem_mem within))
  rw [show (n:ℤ)-1-n = -1 by omega] at back
  have left_ : F 0 (-1) = none := rfl
  let last : Order := ⟨.finished,2,fun i => F i (-1)⟩
  have end_ := one src .rewind (-1) F last (by simp [last,rule,left_])
  change step _ _ = frame .finished 0 (ins F (-1) (fun i => F i (-1))) at end_
  rw [held] at end_
  refine ⟨?_,table src .finished 0 F⟩
  dsimp only
  change run _ _ (2*n+2) = _
  rw [show 2*n+2=(n+1+n)+1 by omega,run,Sequential.run_add,run,forward,turn]
  rw [show (n:ℤ)+displacement 0 = n-1 by simp [displacement,sub_eq_add_neg],back,end_]

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Banks

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Banks.copies
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Banks.all_written
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Banks.rewind
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Banks.physical

import VisitedTrimFixture24

namespace SharpETH.Crosswalk.Finish
open OAI.Algorithms.SubexponentialSAT.Computation
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open Turing
noncomputable section
set_option linter.unusedSimpArgs false
abbrev S := Option Bool
abbrev T := Tape S

inductive PC where
  | scan (seen : Bool) | read (seen : Bool) | put (seen bit : Bool)
  | advance (seen : Bool) | before (seen : Bool) | rewind (seen : Bool)
  | answer (seen : Bool) | finish (seen : Bool)
  deriving DecidableEq, Fintype

def port : PC → Fin 4
  | .scan _ => 1
  | .read _ => 0
  | .answer _ | .finish _ => 3
  | _ => 2

def instruction : PC → S → Bool ⊕ (PC × TM0.Stmt S)
  | .scan seen, a => if a.getD false then .inr (.read seen,.move .right)
      else .inr (.before seen,.write a)
  | .read seen, a => .inr (.put (seen || a.getD false) (a.getD false),.move .right)
  | .put seen b, _ => .inr (.advance seen,.write (some b))
  | .advance seen, _ => .inr (.scan seen,.move .right)
  | .before seen, _ => .inr (.rewind seen,.move .left)
  | .rewind seen, a => if a.isSome then .inr (.rewind seen,.move .left)
      else .inr (.answer seen,.move .right)
  | .answer seen, _ => .inr (.finish seen,.write (some seen))
  | .finish seen,_ => .inl seen

def machine : PrimitiveMachine where
  tapeCount := 4
  stateCount := Fintype.card PC
  inputTape := 0
  start := Fintype.equivFin PC (.scan false)
  scan q := port ((Fintype.equivFin PC).symm q)
  transition q a := (instruction ((Fintype.equivFin PC).symm q) a).map id
    (fun z => (Fintype.equivFin PC z.1,z.2))

structure Bank where
  value : T
  presence : T
  count : T
  answer : T

def Bank.tapes (b : Bank) : Fin 4 → T := ![b.value,b.presence,b.count,b.answer]

def cfg (s : Bool ⊕ PC) (b : Bank) : machine.Cfg :=
  ⟨s.map id (Fintype.equivFin PC), b.tapes⟩

def live (s : PC) (b : Bank) := cfg (.inr s) b
def halted (s : Bool) (b : Bank) := cfg (.inl s) b

private theorem ub0 (b : Bank) (t : T) :
    Function.update b.tapes 0 t = ({b with value:=t} : Bank).tapes := by
  funext i;fin_cases i <;> simp [Bank.tapes,Function.update]
private theorem ub1 (b : Bank) (t : T) :
    Function.update b.tapes 1 t = ({b with presence:=t} : Bank).tapes := by
  funext i;fin_cases i <;> simp [Bank.tapes,Function.update]
private theorem ub2 (b : Bank) (t : T) :
    Function.update b.tapes 2 t = ({b with count:=t} : Bank).tapes := by
  funext i;fin_cases i <;> simp [Bank.tapes,Function.update]
private theorem ub3 (b : Bank) (t : T) :
    Function.update b.tapes 3 t = ({b with answer:=t} : Bank).tapes := by
  funext i;fin_cases i <;> simp [Bank.tapes,Function.update]

private theorem read0 (b : Bank) : b.tapes 0 = b.value := rfl
private theorem read1 (b : Bank) : b.tapes 1 = b.presence := rfl
private theorem read2 (b : Bank) : b.tapes 2 = b.count := rfl
private theorem read3 (b : Bank) : b.tapes 3 = b.answer := rfl

def nextPC (p : PC) (b : Bank) : Bool ⊕ PC := match p with
  | .scan s => if b.presence.head.getD false then .inr (.read s) else .inr (.before s)
  | .read s => .inr (.put (s || b.value.head.getD false) (b.value.head.getD false))
  | .put s _ => .inr (.advance s)
  | .advance s => .inr (.scan s)
  | .before s => .inr (.rewind s)
  | .rewind s => if b.count.head.isSome then .inr (.rewind s) else .inr (.answer s)
  | .answer s => .inr (.finish s)
  | .finish s => .inl s

def nextBank (p : PC) (b : Bank) : Bank := match p with
  | .scan _ => if b.presence.head.getD false then {b with presence:=b.presence.move .right} else b
  | .read _ => {b with value:=b.value.move .right}
  | .put _ bit => {b with count:=b.count.write (some bit)}
  | .advance _ => {b with count:=b.count.move .right}
  | .before _ => {b with count:=b.count.move .left}
  | .rewind _ => if b.count.head.isSome then {b with count:=b.count.move .left}
      else {b with count:=b.count.move .right}
  | .answer s => {b with answer:=b.answer.write (some s)}
  | .finish _ => b

theorem actual_step (p : PC) (b : Bank) :
    machine.step (live p b) = some (cfg (nextPC p b) (nextBank p b)) := by
  cases p <;>
    simp only [PrimitiveMachine.step,live,cfg,machine,Sum.map_inr,Equiv.symm_apply_apply,
      port,read0,read1,read2,read3,instruction,nextPC,nextBank]
  all_goals try split_ifs
  all_goals
    simp [Sum.map,ub0,ub1,ub2,ub3,Tape.write_self,read0,read1,read2,read3]

def cursor (l r : List Bool) : T := Tape.mk₂ (l.map some) (r.map some)

@[simp] theorem head_cursor_cons (l : List Bool) (b : Bool) (r : List Bool) :
    (cursor l (b::r)).head = some b := rfl
@[simp] theorem head_cursor_nil (l : List Bool) : (cursor l []).head = none := rfl
@[simp] theorem cursor_right (l r : List Bool) (b : Bool) :
    (cursor l (b::r)).move .right = cursor (b::l) r := by
  simp [cursor,Tape.mk₂,ListBlank.head_mk,ListBlank.tail_mk,ListBlank.cons_mk]
theorem cursor_left (l r : List Bool) (b : Bool) :
    (cursor (b::l) r).move .left = cursor l (b::r) := by
  rw [← cursor_right,Tape.move_right_left]
theorem cursor_write (l : List Bool) (b : Bool) :
    (cursor l []).write (some b) = cursor l [b] := by
  unfold cursor Tape.mk₂ Tape.mk' Tape.write
  rfl
theorem cursor_origin_left_head (r : List Bool) : ((cursor [] r).move .left).head = none := rfl
theorem write_flag (b : Bool) : (cursor [] []).write (some b) = Tape.mk₁ [some b] :=
  cursor_write [] b

/-- The file has a present bit at each word entry, with the specified data
bit. Only the very next presence symbol must decode to false. No assumption
is made on other cells or on the representation of false (none/some false). -/
def File : T → T → List Bool → Prop
  | _,p,[] => p.head.getD false = false
  | v,p,b::ys => p.head.getD false = true ∧ v.head.getD false = b ∧
      File (v.move .right) (p.move .right) ys

theorem file_of_coordinates (v p : T) (y : List Bool)
    (hp : ∀ j : Nat, j ≤ y.length → (p.nth (j : Int)).getD false = decide (j < y.length))
    (hv : ∀ (j : Nat) (h : j < y.length), (v.nth (j : Int)).getD false = y[j]) :
    File v p y := by
  induction y generalizing v p with
  | nil => simpa [File,Tape.nth_zero] using hp 0 (by simp)
  | cons b ys ih =>
    refine ⟨?_,?_,ih _ _ ?_ ?_⟩
    · simpa [Tape.nth_zero] using hp 0 (by simp)
    · simpa [Tape.nth_zero] using hv 0 (by simp)
    · intro j hj
      simpa [Tape.move_right_nth] using hp (j+1) (by simpa using hj)
    · intro j hj
      simpa [Tape.move_right_nth] using hv (j+1) (by simpa using hj)


theorem copy_phase (s : Bool) (l : List Bool) (v p : T) (y : List Bool) (h : File v p y) :
    ∃ v' p' : T, Trace machine.step (4 * y.length)
      (live (.scan s) ⟨v,p,cursor l [],cursor [] []⟩)
      (live (.scan (s || y.any id)) ⟨v',p',cursor (y.reverse ++ l) [],cursor [] []⟩) ∧
      p'.head.getD false = false := by
  induction y generalizing s l v p with
  | nil => exact ⟨v,p,by simpa using (Trace.refl (step:=machine.step)
      (live (.scan s) ⟨v,p,cursor l [],cursor [] []⟩)),h⟩
  | cons b y ih =>
    obtain ⟨hp,hv,hr⟩ := h
    let v₁ := v.move .right
    let p₁ := p.move .right
    let s₁ := s || b
    have t1 : machine.step (live (.scan s) ⟨v,p,cursor l [],cursor [] []⟩) =
        some (live (.read s) ⟨v,p₁,cursor l [],cursor [] []⟩) := by
      rw [actual_step]; simp [nextPC,nextBank,hp,p₁,live]
    have t2 : machine.step (live (.read s) ⟨v,p₁,cursor l [],cursor [] []⟩) =
        some (live (.put s₁ b) ⟨v₁,p₁,cursor l [],cursor [] []⟩) := by
      rw [actual_step]; simp [nextPC,nextBank,hv,s₁,v₁,live]
    have t3 : machine.step (live (.put s₁ b) ⟨v₁,p₁,cursor l [],cursor [] []⟩) =
        some (live (.advance s₁) ⟨v₁,p₁,cursor l [b],cursor [] []⟩) := by
      rw [actual_step]; simp [nextPC,nextBank,cursor_write,live]
    have t4 : machine.step (live (.advance s₁) ⟨v₁,p₁,cursor l [b],cursor [] []⟩) =
        some (live (.scan s₁) ⟨v₁,p₁,cursor (b::l) [],cursor [] []⟩) := by
      rw [actual_step]; simp [nextPC,nextBank,live]
    obtain ⟨v',p',tr,hp'⟩ := ih s₁ (b::l) v₁ p₁ hr
    refine ⟨v',p',?_,hp'⟩
    have tr' := Trace.cons t1 (Trace.cons t2 (Trace.cons t3 (Trace.cons t4 tr)))
    simpa [s₁,Bool.or_assoc,List.reverse_cons,List.append_assoc,Nat.mul_add] using tr'

theorem rewind_phase (s : Bool) (l r : List Bool) (v p : T) :
    Trace machine.step (l.length + 1)
      (live (.rewind s) ⟨v,p,(cursor l r).move .left,cursor [] []⟩)
      (live (.answer s) ⟨v,p,cursor [] (l.reverse ++ r),cursor [] []⟩) := by
  induction l generalizing r with
  | nil =>
    have t : machine.step (live (.rewind s) ⟨v,p,(cursor [] r).move .left,cursor [] []⟩) =
        some (live (.answer s) ⟨v,p,cursor [] r,cursor [] []⟩) := by
      rw [actual_step]
      simp [nextPC,nextBank,cursor_origin_left_head,Tape.move_left_right,live]
    simpa using (Trace.cons t (Trace.refl _))
  | cons b l ih =>
    rw [cursor_left]
    have t : machine.step (live (.rewind s) ⟨v,p,cursor l (b::r),cursor [] []⟩) =
        some (live (.rewind s) ⟨v,p,(cursor l (b::r)).move .left,cursor [] []⟩) := by
      rw [actual_step]; simp [nextPC,nextBank,live]
    have tr := Trace.cons t (ih (b::r))
    simpa [List.reverse_cons,List.append_assoc] using tr

/-- Exact ordinary official-style primitive trace. The auxiliary value/presence
tapes need not be physically blank wherever the encoded file is absent. -/
theorem output_trace (v p : T) (y : List Bool) (h : File v p y) :
    ∃ v' p' : T, Trace machine.step (5 * y.length + 5)
      (live (.scan false) ⟨v,p,cursor [] [],cursor [] []⟩)
      (halted (y.any id) ⟨v',p',Tape.mk₁ (y.map some),Tape.mk₁ [some (y.any id)]⟩) := by
  obtain ⟨v',p',copy,hend⟩ := copy_phase false [] v p y h
  simp only [Bool.false_or,List.append_nil] at copy
  let b := y.any id
  let l := y.reverse
  have t1 : machine.step (live (.scan b) ⟨v',p',cursor l [],cursor [] []⟩) =
      some (live (.before b) ⟨v',p',cursor l [],cursor [] []⟩) := by
    rw [actual_step]; simp [nextPC,nextBank,hend,live]
  have t2 : machine.step (live (.before b) ⟨v',p',cursor l [],cursor [] []⟩) =
      some (live (.rewind b) ⟨v',p',(cursor l []).move .left,cursor [] []⟩) := by
    rw [actual_step]; rfl
  have rewind := rewind_phase b l [] v' p'
  simp only [l,List.reverse_reverse,List.append_nil,List.length_reverse] at rewind
  have t3 : machine.step (live (.answer b) ⟨v',p',cursor [] y,cursor [] []⟩) =
      some (live (.finish b) ⟨v',p',cursor [] y,Tape.mk₁ [some b]⟩) := by
    rw [actual_step]; simp [nextPC,nextBank,write_flag,live]
  have t4 : machine.step (live (.finish b) ⟨v',p',cursor [] y,Tape.mk₁ [some b]⟩) =
      some (halted b ⟨v',p',cursor [] y,Tape.mk₁ [some b]⟩) := by
    rw [actual_step]; rfl
  have tr := copy.trans (Trace.cons t1 (Trace.cons t2 (rewind.trans
      (Trace.cons t3 (Trace.cons t4 (Trace.refl _))))))
  refine ⟨v',p',?_⟩
  convert tr using 1; omega

theorem output_prefix_radius {c d : LocatedCfg machine} (n len : Nat)
    (tr : Trace (locatedStep machine) n c d) (h : n ≤ 5 * len + 5)
    (i : Fin machine.tapeCount) :
    c.position i - (5 * (len : Int) + 5) ≤ d.position i ∧
      d.position i ≤ c.position i + (5 * (len : Int) + 5) := by
  have := locatedTrace_position_bounds tr i
  constructor <;> omega

#print axioms file_of_coordinates
#print axioms output_trace
#print axioms output_prefix_radius

end
end SharpETH.Crosswalk.Finish

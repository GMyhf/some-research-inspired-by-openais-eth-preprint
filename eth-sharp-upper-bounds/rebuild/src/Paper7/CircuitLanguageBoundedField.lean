import Paper7.CircuitLanguageBoundedNumeral
import Paper7.CircuitLanguageCounterChoice
import Paper7.CircuitOracleTaggedScan

/-! The capped numeral reader consumes the actual input field on the
standard two-track tape. Reading, selecting the digit routine,
advancing and returning to the guard are all physical transitions. -/
namespace Paper7.CircuitLanguages.Preparation.Bounded
open Relativized Counter Control WordSimulation.MultiTape.CounterCode
open WordSimulation.MultiTape.CounterCode.Stmt

def tape (s : Tape) (left : ℕ) (u : Acc) := frame (s.set 2 left) u.value u.credit u.errors 0
def dataAt (s : Tape) (pos left : ℕ) (u : Acc) : Data 10 := ⟨pos,(tape s left u).reg,s.out⟩

def advance : Snap 10→Micro 10 := fun _ => ⟨.right,fun j => if j=2 then .left else .stay,none⟩
def selected : Piece 10 := choose (fun sn => sn.value) (.arith (digit true)) (.arith (digit false))
def iteration : Piece 10 := selected.thenDo (.ofCode (single advance))
def test (sn : Snap 10) := !(sn.zero 2)
def reader : Piece 10 := loopPiece test iteration

theorem more (s : Tape) (u : Acc) (w : Word) (p left : ℕ) :
    guardAt test (Fields.word w) (dataAt s p left u)=decide (left≠0) := by
  simp [guardAt,test,snapshot,Data.atPC,dataAt,tape,frame,Store.set,update]

theorem digit_run (l t : Word) (A : Word→Bool) (s : Tape) (b : Bool) (left : ℕ) (u : Acc) :
    Runs iteration (Fields.word (l++b::t)) A (dataAt s l.length (left+1) u)
      (dataAt s (l.length+1) left (add u b)) (9*u.value+8) := by
  let x := Fields.word (l++b::t)
  let d := dataAt s l.length (left+1) u
  let mid := dataAt s l.length (left+1) (add u b)
  obtain ⟨a,limit,run⟩ := updated (s.set 2 (left+1)) b u.value u.credit u.errors
  have arithmetic : Runs (.arith (digit b)) x A d mid a := run_arith x A (l.length:ℤ) run
  have g : guardAt (fun sn : Snap 10 => sn.value) x d=b := (Tagged.at_first l t b).1
  have chosen : Runs selected x A d mid (1+a) := by
    cases b
    · exact chosen_no _ _ _ _ _ _ _ g arithmetic
    · exact chosen_yes _ _ _ _ _ _ _ g arithmetic
  have step := actual advance x A mid
  have end_ : effect (advance (snapshot x (mid.atPC (0:Fin 2)))) mid=dataAt s (l.length+1) left (add u b) := by
    unfold effect
    congr 1
    · funext i
      fin_cases i <;> simp +decide [advance,mid,dataAt,tape,frame,Store.set,update,Move.nat]
    · simp [advance,mid,dataAt]
  rw [end_] at step
  exact run_more (run_join chosen step) (by omega)

theorem traversed (l u tail : Word) (A : Word→Bool) (s : Tape) (a : Acc) (cap : ℕ) (credit : a.value+a.credit=cap) :
    ∃t≤u.length*(9*cap+10),steps reader.code (Fields.word (l++(u++tail))) A
      ((dataAt s l.length u.length a).atPC reader.code.first) t=
      (dataAt s (l.length+u.length) 0 (u.foldl add a)).atPC reader.code.first := by
  induction u generalizing l a with
  | nil => exact ⟨0,by simp,by simp [steps]⟩
  | cons b u ih =>
    let x := Fields.word (l++b::(u++tail))
    have n := digit_run l (u++tail) A s b u.length a
    have first := one_round test iteration x A _ _ _ (by rw [show x=Fields.word (l++b::(u++tail)) from rfl,more];simp) n
    obtain ⟨t,le,first⟩ := first
    have nextCredit : (add a b).value+(add a b).credit=cap := by
      dsimp only [add];omega
    obtain ⟨v,vb,recall⟩ := ih (l++[b]) (add a b) nextCredit
    have rest : steps reader.code x A ((dataAt s (l.length+1) u.length (add a b)).atPC reader.code.first) v=
        (dataAt s (l.length+(u.length+1)) 0 (u.foldl add (add a b))).atPC reader.code.first := by
      simpa only [x,List.length_append,List.length_singleton,List.append_assoc,List.singleton_append,
        Nat.add_assoc,Nat.add_comm 1 u.length] using recall
    refine ⟨t+v,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul];omega
    · rw [add_steps]
      change steps reader.code x A (steps reader.code x A ((dataAt s l.length (u.length+1) a).atPC reader.code.first) t) v=_
      rw [show steps reader.code x A ((dataAt s l.length (u.length+1) a).atPC reader.code.first) t=
        (dataAt s (l.length+1) u.length (add a b)).atPC reader.code.first from first,rest]
      rfl

theorem physical_field (l u tail : Word) (A : Word→Bool) (s : Tape) (cap : ℕ) :
    let final := u.foldl add (start cap)
    Runs reader (Fields.word (l++(u++tail))) A (dataAt s l.length u.length (start cap))
      (dataAt s (l.length+u.length) 0 final) (u.length*(9*cap+10)) ∧
      represents cap (FiniteThreshold.number u.get) final := by
  obtain ⟨v,le,done⟩ := traversed l u tail A s (start cap) cap (by simp [start])
  refine ⟨⟨reader.code.first,v,le,done,?_⟩,decoded u cap⟩
  change (looping test iteration.code).fetch (top _) _=_
  rw [head_op,if_neg]
  change ¬guardAt test _ (dataAt s (l.length+u.length) 0 (u.foldl add (start cap)))=true
  rw [more];decide

end Paper7.CircuitLanguages.Preparation.Bounded
#print axioms Paper7.CircuitLanguages.Preparation.Bounded.physical_field

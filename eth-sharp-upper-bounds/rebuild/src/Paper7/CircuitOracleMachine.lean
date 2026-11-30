import Paper7.CircuitOracleAddress
import Paper7.ReductionVerifierModel

/-! Ordinary finite-control oracle machines on the existing two-track
two-sided multitape configurations. An ask transition inspects the
already written dedicated query tape. All writing and positioning
uses one ordinary head movement per physical transition. -/

namespace Paper7.CircuitLanguages.Relativized
open WordSimulation.MultiTape ReductionCalls

inductive Command (q k : ℕ) where
  | halt
  | localOp (a : Action q k 2)
  | ask (zero one : Action q k 2)

structure Machine (q k : ℕ) where
  table : Vector (Command q k) (2^(q+k*2))
  port : Fin k
  separate : port.val≠0
  control : Fin q→Bool
  accept : Fin q

namespace Machine
variable (M : Machine q k)

def command (C : Config q k 2) := M.table[code (read C)]

def source (n : ℕ) : Start n n q k 2 :=
  ⟨M.control,fun _ => false,fun j i b => if j.val=0 then
    if b.val=0 then .inl i else .inr true else .inr false⟩

def initial (x : ReductionLanguages.Input) : Config q k 2 :=
  WordSimulation.MultiTape.initial (M.source x.1) x.2

def scan (C : Config q k 2) (i : ℕ) : ℕ→Word
  | 0 => []
  | fuel+1 => if C.tape M.port (i:ℤ) 1 then C.tape M.port (i:ℤ) 0::scan C (i+1) fuel else []

theorem scan_length (C : Config q k 2) (i cap : ℕ) : (M.scan C i cap).length≤cap := by
  induction cap generalizing i with
  | zero => rfl
  | succ c ih =>
    rw [scan]
    split
    · simpa using Nat.succ_le_succ (ih (i+1))
    · simp

theorem scan_blank (C : Config q k 2) (i t extra : ℕ) (blank : C.tape M.port ((i+t:ℕ):ℤ) 1=false) :
    M.scan C i (t+extra)=M.scan C i t := by
  induction t generalizing i with
  | zero =>
    cases extra with
    | zero => rfl
    | succ u => simp only [Nat.add_zero] at blank; simp [scan,blank]
  | succ t ih =>
    rw [Nat.succ_add,scan,scan]
    split
    · rw [ih (i+1) (by simpa only [Nat.succ_eq_add_one,Nat.add_right_comm,Nat.add_assoc,Nat.add_comm 1 t] using blank)]
    · rfl

def Ready (C : Config q k 2) (t : ℕ) := C.head M.port≤t ∧
  ∀ i : ℕ, t ≤ i → C.tape M.port (i:ℤ) 1=false

theorem ready_initial (x : ReductionLanguages.Input) : M.Ready (M.initial x) 0 := by
  constructor
  · simp [initial,WordSimulation.MultiTape.initial]
  · intro i _
    simp [initial,WordSimulation.MultiTape.initial,initialCell,source,M.separate,seedValue]

theorem ready_action (C : Config q k 2) (t : ℕ) (r : M.Ready C t) (a : Action q k 2) :
    M.Ready (applyAction a C) (t+1) := by
  have h := r.1
  constructor
  · change C.head M.port+displacement _≤_
    unfold displacement
    split <;> (try split) <;> omega
  · intro i big
    change (if (i:ℤ)=C.head M.port then _ else _)=false
    rw [if_neg (by omega),r.2 i (by omega)]

theorem written_query (C : Config q k 2) (elapsed extra : ℕ) (reachable : M.Ready C elapsed) :
    M.scan C 0 (elapsed+extra)=M.scan C 0 elapsed :=
  M.scan_blank C 0 elapsed extra (by simpa using reachable.2 elapsed le_rfl)

def readout (C : Config q k 2) : Bool := match M.command C with
  | .halt => C.register M.accept
  | _ => false

def tick (answer : Word→Bool) (time : ℕ) (C : Config q k 2) := match M.command C with
  | .halt => C
  | .localOp a => applyAction a C
  | .ask a b => applyAction (if answer (M.scan C 0 time) then b else a) C

def execute (answer : Word→Bool) (elapsed : ℕ) (C : Config q k 2) : ℕ→Config q k 2
  | 0 => C
  | t+1 => execute answer (elapsed+1) (M.tick answer elapsed C) t

def plan (elapsed : ℕ) (C : Config q k 2) : ℕ→Plan (Config q k 2) Word Bool Bool
  | 0 => .done C (M.readout C)
  | t+1 => match M.command C with
    | .halt => .done C (C.register M.accept)
    | .localOp a => .localStep C (plan (elapsed+1) (applyAction a C) t)
    | .ask a b => .call C (M.scan C 0 elapsed) (fun z => plan (elapsed+1) (applyAction (if z then b else a) C) t)

theorem stays (answer : Word→Bool) (elapsed t : ℕ) (C : Config q k 2) (stop : M.command C=.halt) :
    M.execute answer elapsed C t=C := by
  induction t generalizing elapsed with
  | zero => rfl
  | succ t ih => rw [execute,tick,stop]; exact ih _

theorem plan_exact (answer : Word→Bool) (elapsed t : ℕ) (C : Config q k 2) :
    result answer (M.plan elapsed C t)=M.readout (M.execute answer elapsed C t) ∧
    localWork answer (M.plan elapsed C t)+(queries answer (M.plan elapsed C t)).length≤t ∧
    ∀a∈queries answer (M.plan elapsed C t),a.length≤elapsed+t := by
  induction t generalizing elapsed C with
  | zero => simp [plan,ReductionCalls.result,execute,localWork,queries]
  | succ t ih =>
    rw [plan,execute,tick]
    cases op : M.command C with
    | halt => simp [M.stays answer _ _ C op,readout,op,ReductionCalls.result,localWork,queries]
    | localOp a =>
      obtain ⟨out,work,sizes⟩ := ih (elapsed+1) (applyAction a C)
      exact ⟨out,by simp only [localWork,queries]; omega,fun x h => (sizes x h).trans_eq (by omega)⟩
    | ask a b =>
      let ans := answer (M.scan C 0 elapsed)
      obtain ⟨out,work,sizes⟩ := ih (elapsed+1) (applyAction (if ans then b else a) C)
      refine ⟨out,?_,?_⟩
      · simp only [localWork,queries,List.length_cons]
        dsimp only [ans] at work
        omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|past
        · exact (M.scan_length C 0 elapsed).trans (by omega)
        · exact (sizes x past).trans_eq (by omega)

end Machine
end Paper7.CircuitLanguages.Relativized
#print axioms Paper7.CircuitLanguages.Relativized.Machine.written_query
#print axioms Paper7.CircuitLanguages.Relativized.Machine.plan_exact

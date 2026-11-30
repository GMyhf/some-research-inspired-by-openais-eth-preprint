import Paper7.CircuitOracleCounterHeader
import Paper7.CircuitOracleCounterPadding

/-! For each clocked nondeterministic machine, one fixed ordinary oracle
machine writes the canonical decision query from the original binary
input, generates the required zero padding, obtains the oracle answer
and halts. The same program works for a fixed count-bit field. -/
namespace Paper7.CircuitLanguages.Relativized.SquareMachine
open Counter
abbrev Program := Payload.Program

def lead (m : Program) (d : Option ℕ) := (Payload.request m d []).word
def keep (i : Fin 10) := decide (i=0 ∨ i=1)
def growth (n : ℕ) := 2^(Fields.root 1 n)

theorem payload_bits (m : Program) (d : Option ℕ) (x : Word) :
    (Payload.request m d x).word=lead m d++x := by
  cases d <;> simp [lead,Payload.request,Payload.Request.word,List.append_assoc]

def writer (m : Program) (d : Option ℕ) : Piece 10 :=
  (front (lead m d) 9 keep).thenDo (.arith (Padding.code (lead m d).length m.2.2.2))

def cost (m : Program) (d : Option ℕ) (n : ℕ) := let c := (lead m d).length
  3*n+2*c+8+1+Padding.time n c m.2.2.2+3

theorem query_run (m : Program) (d : Option ℕ) (x : ReductionLanguages.Input) (A : Word→Bool) :
    let M := (writer m d).ask
    ∃t≤cost m d x.1,let C := M.execute A 0 (M.initial x) t
      M.command C=.halt ∧ M.readout C=A (derived (Payload.pad growth) (Payload.request m d (sourceWord x)).word) := by
  let l := lead m d
  let k := m.2.2.2
  let z := (Payload.request m d (sourceWord x)).word
  let w := true::header z
  have first := front_end l x A (9:Fin 10) keep
  have frontData : ready l x 9 keep=⟨x.1,(Padding.plain x.1 x.1 w).reg,w⟩ := by
    unfold ready
    congr 1
    · funext i
      fin_cases i <;> simp +decide [saved,Padding.plain]
    · simp [w,z,payload_bits,l]
  rw [frontData] at first
  obtain ⟨v,lim,t,pad,correct⟩ := Padding.full x.1 l.length k w
  have second := run_more (run_arith x A (x.1:ℤ) pad) lim
  obtain ⟨u,clk,stop,read⟩ := ask_run (run_join first second)
  refine ⟨u,clk,stop,read.trans (congrArg A ?_)⟩
  change t.out=derived (Payload.pad growth) z
  have length : z.length=x.1+l.length := by
    simp [z,payload_bits,l,sourceWord,Nat.add_comm]
  have costMatch : Payload.work z=(x.1+2)^k := by
    change Payload.work (Payload.request m d (sourceWord x)).word=_
    rw [Payload.work,Payload.loaded]
    simp [Payload.request,Payload.clock,k,sourceWord]
  rw [correct,derived,Payload.pad,costMatch,length]
  have amount (a b v : ℕ) : a+b+v-a=b+v := by omega
  rw [amount]
  rfl

theorem verdict (m : Program) (d : Option ℕ) (x : ReductionLanguages.Input) (r : Raw→Bool) :
    let A := (Payload.scheme growth).oracle r
    let M := (writer m d).ask
    ∃t≤cost m d x.1,let C := M.execute A 0 (M.initial x) t
      M.command C=.halt ∧ M.readout C=Payload.select d
        (m.2.2.1.count A 0 (m.2.2.1.main.initial x) (Payload.clock m x.1)) := by
  let A := (Payload.scheme growth).oracle r
  obtain ⟨t,le,halt,ans⟩ := query_run m d x A
  refine ⟨t,le,halt,ans.trans ?_⟩
  have same : Fields.word (sourceWord x)=x := Fields.word_bits x
  simpa only [same,show (sourceWord x).length=x.1 by simp [sourceWord]] using
    Payload.original growth r m d (sourceWord x)

theorem decision (m : Program) (r : Raw→Bool) :
    let A := (Payload.scheme growth).oracle r
    DecidesWithin (writer m none).ask A (fun x =>
      0<m.2.2.1.count A 0 (m.2.2.1.main.initial x) (Payload.clock m x.1)) (cost m none) := by
  dsimp only
  intro x
  obtain ⟨t,le,halt,answer⟩ := verdict m none x r
  exact ⟨t,le,halt,by rw [answer];simp [Payload.select,Nat.pos_iff_ne_zero]⟩

end Paper7.CircuitLanguages.Relativized.SquareMachine
#print axioms Paper7.CircuitLanguages.Relativized.SquareMachine.verdict
#print axioms Paper7.CircuitLanguages.Relativized.SquareMachine.decision

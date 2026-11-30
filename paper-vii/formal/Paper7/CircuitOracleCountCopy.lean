import Paper7.CircuitOracleCountBank
import Paper7.CircuitOracleCounterInput
import Paper7.CircuitOracleCounterPieces

/-! Copy the actual original input into the current query and physically
rewind it for the next digit. One reserved head measures the copy and
is zero again at the end of the rewind. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CountBank

def transfer (writer : Bool→Option Bool) := (Piece.ofCode (scan writer (fun i : Fin 13=>decide (i=12)))).thenDo (.ofCode (rewind 12))

theorem copy_run (x : ReductionLanguages.Input) (A : Word→Bool) (r : Fin 13→ℕ) (out : Word) (blank : r 12=0)
    (writer : Bool→Option Bool) :
    Runs (transfer writer) x A ⟨0,r,out⟩ ⟨0,r,out++(sourceWord x).filterMap writer⟩ (2*x.1+1) := by
  let s : Data 13 := ⟨0,r,out⟩
  let t : Data 13 := ⟨x.1,fun i=>r i+if decide (i=12)=true then x.1 else 0,out++(sourceWord x).filterMap writer⟩
  have first : Runs (.ofCode (scan writer (fun i : Fin 13=>decide (i=12)))) x A s t x.1 :=
    ⟨(0:Fin 1),scan_end x A writer (fun i : Fin 13=>decide (i=12)) s rfl⟩
  have end_ : rewound t 12 (t.regs 12)=⟨0,r,out++(sourceWord x).filterMap writer⟩ := by
    simp [t,rewound,blank]
    funext i;by_cases e : i=12 <;> simp [e,blank]
  have second : Runs (.ofCode (rewind (12:Fin 13))) x A t ⟨0,r,out++(sourceWord x).filterMap writer⟩ x.1 := by
    refine ⟨(0:Fin 1),?_⟩
    have h := rewind_end x A t (12:Fin 13)
    rw [end_] at h
    simpa [t,blank] using h
  apply run_more (run_join first second)
  omega

end Paper7.CircuitLanguages.Relativized.Counter.CountBank
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CountBank.copy_run

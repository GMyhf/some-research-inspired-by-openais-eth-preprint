import Paper7.CircuitOracleCounterPieces

/-! A fixed program prints the actual derived-address header of a
constant lead followed by the unmodified original binary input.
It measures the input in a first pass, rewinds the physical head and
copies each source bit, including trailing zeros, on its second pass. -/
namespace Paper7.CircuitLanguages.Relativized.Counter

def startWord (lead : Word) : Word := true::List.replicate lead.length true
def mark (back : Fin r) (keep : Fin r→Bool) (j : Fin r) := decide (j=back) || keep j

def front (lead : Word) (back : Fin r) (keep : Fin r→Bool) : Piece r :=
  ((((Piece.write (startWord lead)).thenDo (.ofCode (scan (fun _ => some true) (mark back keep)))).thenDo
    (.ofCode (rewind back))).thenDo (.write (false::lead))).thenDo (.ofCode (scan some (fun _ => false)))

def saved (x : ReductionLanguages.Input) (back : Fin r) (keep : Fin r→Bool) (j : Fin r) :=
  if j≠back ∧ keep j then x.1 else 0

def ready (lead : Word) (x : ReductionLanguages.Input) (back : Fin r) (keep : Fin r→Bool) : Data r :=
  ⟨x.1,saved x back keep,true::header (lead++sourceWord x)⟩

theorem filter_true (w : Word) : w.filterMap (fun _ => some true)=List.replicate w.length true := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [ih,List.replicate_succ]

theorem front_end (lead : Word) (x : ReductionLanguages.Input) (A : Word→Bool) (back : Fin r) (keep : Fin r→Bool) :
    Runs (front lead back keep) x A Data.empty (ready lead x back keep) (3*x.1+2*lead.length+8) := by
  let initial : Data r := {Data.empty with word:=startWord lead}
  let measured : Data r := ⟨x.1,fun j => if mark back keep j then x.1 else 0,
    startWord lead++List.replicate x.1 true⟩
  let reset := rewound measured back (measured.regs back)
  let named := {reset with word:=reset.word++(false::lead)}
  have L : Runs (.write (startWord lead)) x A Data.empty initial ((startWord lead).length+1) :=
    run_write _ _ _ _
  have S : Runs (.ofCode (scan (fun _ => some true) (mark back keep))) x A initial measured x.1 := by
    refine ⟨(0:Fin 1),?_⟩
    simpa [initial,Data.empty,measured,filter_true,sourceWord] using
      scan_end x A (fun _ => some true) (mark back keep) initial rfl
  have lengthFound : measured.regs back=x.1 := by simp [measured,mark]
  have R : Runs (.ofCode (rewind back)) x A measured reset x.1 := by
    exact ⟨(0:Fin 1),by simpa only [reset,lengthFound] using rewind_end x A measured back⟩
  have W : Runs (.write (false::lead)) x A reset named ((false::lead).length+1) := run_write _ _ _ _
  have start : named.cursor=0 := by simp [named,reset,rewound,measured,mark]
  have C : Runs (.ofCode (scan some (fun _ => false))) x A named (ready lead x back keep) x.1 := by
    obtain h := scan_end x A some (fun _ => false) named start
    refine ⟨(0:Fin 1),?_⟩
    have final : (⟨x.1,fun j => named.regs j+if false then x.1 else 0,
        named.word++(sourceWord x).filterMap some⟩ : Data r)=ready lead x back keep := by
      congr 1
      · funext j
        by_cases eq : j=back <;> simp [named,reset,rewound,measured,mark,saved,eq]
      · change (((startWord lead++List.replicate x.1 true)++(false::lead))++(sourceWord x).filterMap some)=true::header (lead++sourceWord x)
        simp only [startWord,header,Fields.unary,List.length_append,List.filterMap_some,List.cons_append,List.append_assoc]
        rw [show (sourceWord x).length=x.1 by simp [sourceWord]]
        rw [List.replicate_add lead.length x.1]
        simp only [List.append_assoc,List.nil_append]
    rw [final] at h
    exact h
  have allRuns := run_join (run_join (run_join (run_join L S) R) W) C
  apply run_more allRuns
  simp [startWord]
  omega

end Paper7.CircuitLanguages.Relativized.Counter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.front_end

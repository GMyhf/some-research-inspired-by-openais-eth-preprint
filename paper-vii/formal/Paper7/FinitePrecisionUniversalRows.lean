import Paper7.FinitePrecisionUniversalTape

/-! Produce both expressions of every universal gate row in one pass
over its actual legal options. The shared digit reader is executed once
per option, and the output-selector pass visits the actual gate indices. -/

namespace Paper7.UniversalGenerator
open UniversalCodec HamiltonianReachCircuit BooleanExpressions
variable {s n:ℕ}

structure Row (I:Type) where
  valid : Expr I
  output : Expr I
  options : ℕ
  digitVisits : ℕ

def choices : List (Code s n)→Row (UniversalRow.Input s n)
  | []=>⟨.constant false,.constant false,0,0⟩
  | g::gs=>
    let h:=tapeTest g
    let tail:=choices gs
    ⟨.or h.1 tail.valid,.or (.and h.1 (UniversalRow.gateExpr g)) tail.output,
      tail.options+1,tail.digitVisits+h.2⟩

theorem choices_spec (hn:n≤s) (cs:List (Code s n)) :
    choices cs=⟨anyExpr (cs.map (fun g=>UniversalRow.test (width s) Sum.inl (bits g))),
      anyExpr (cs.map (fun g=>.and (UniversalRow.test (width s) Sum.inl (bits g)) (UniversalRow.gateExpr g))),
      cs.length,cs.length*width s⟩ := by
  induction cs with
  | nil=>simp [choices,anyExpr]
  | cons g gs ih=>
    have h:number g<2^width s:=(number_bound hn g).trans_le (Nat.le_pow_clog (by decide) _)
    rw [choices,tape_spec,numericTest_spec _ _ _ h,ih]
    simp [anyExpr,bits,Nat.add_mul]

def row (s n:ℕ) :=choices (UniversalRow.codes s n)

theorem row_spec (s n:ℕ) (hn:n≤s) : row s n=⟨UniversalRow.valid s n,UniversalRow.output s n,
    2+s+n^2,(2+s+n^2)*width s⟩ :=by rw [row,choices_spec hn,UniversalRow.codes_length];rfl

structure Final (I:Type) where
  output : Expr I
  options : ℕ
  digitVisits : ℕ

def selects : List (Fin s)→Final (Fin (width s)⊕Fin s)
  | []=>⟨.constant false,0,0⟩
  | i::is=>
    let h:=numericTest (width s) Sum.inl i.val
    let tail:=selects is
    ⟨.or (.and h.1 (.input (.inr i))) tail.output,tail.options+1,tail.digitVisits+h.2⟩

theorem selects_spec (cs:List (Fin s)) :
    selects cs=⟨anyExpr (cs.map (fun i=>.and
      (UniversalRow.test (width s) Sum.inl (FiniteThreshold.digits (width s) i.val)) (.input (.inr i)))),
      cs.length,cs.length*width s⟩ := by
  induction cs with
  | nil=>simp [selects,anyExpr]
  | cons i is ih=>
    rw [selects,numericTest_spec _ _ _ (UniversalOutput.index_bound i),ih]
    simp [anyExpr,Nat.add_mul]

theorem final_spec (s:ℕ) : selects (List.finRange s)=⟨UniversalOutput.selector s,s,s*width s⟩:=by
  rw [selects_spec];simp [UniversalOutput.selector,List.finRange];rfl

#print axioms row_spec
#print axioms final_spec
end Paper7.UniversalGenerator

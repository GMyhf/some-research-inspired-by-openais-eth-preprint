import CP131.RawBudgetEndpoint

namespace Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded
open SharedCircuit TruthCNF CircuitEncoding NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

/-- Executable reference for the variable field ABI. Input is consumed in
MSB order and zero-width and zero-padded words are accepted. -/
def readBudget (xs : List Bool) : Option (Nat × List Bool) := do
  let (r, rest) ← Code.readUnary xs
  Code.readNumber r rest

def readPair (xs : List Bool) : Option (Nat × Nat) := do
  let (k,left) ← readBudget xs
  let (h,rest) ← readBudget left
  if rest.isEmpty then return (k,h) else none

theorem budgetRoundTrip (r z : Nat) (ok : z<2^r) (tail : List Bool) :
    readBudget (budgetField r z ++ tail) = some (z,tail) := by
  simp only [readBudget,budgetField,Fields.unary,List.append_assoc,List.cons_append,List.nil_append,
    Code.unary_ok,bind,Option.bind_some,Code.read_field r z ok]

theorem pairRoundTrip (r k s h : Nat) (kk : k<2^r) (hh : h<2^s) (tail : List Bool) :
    readPair (budgetField r k ++ (budgetField s h ++ tail)) =
      (if tail=[] then some (k,h) else none) := by
  unfold readPair
  rw [budgetRoundTrip _ _ kk]
  simp only [bind,Option.bind_some]
  rw [budgetRoundTrip _ _ hh]
  cases tail <;> rfl

def exampleGraph : Graph 4 1 := .push .empty (.constant true)

/-- On precisely the old circuit/output ABI, representable 4 and overflowing
8 give byte-identical requests, while the desired clipped frames differ. -/
theorem originalCollision :
    bare exampleGraph 0 4 0 = bare exampleGraph 0 8 0 ∧
    originalInput exampleGraph 0 4 0 ≠ originalInput exampleGraph 0 8 0 := by
  have b : Code.width 4 1=3 := by decide
  have same : Code.field 3 4 = Code.field 3 8 := by decide
  have diff : Code.field 3 4 ≠ Code.field 3 5 := by decide
  refine ⟨by simp only [bare,b,same], ?_⟩
  intro eq
  have cells := congrArg Fields.bits eq
  simp only [originalInput,Fields.bits_word,bare,b] at cells
  have bad : Code.field 3 4 = Code.field 3 5 := List.append_cancel_right (List.append_cancel_left cells)
  exact diff bad

set_option exponentiation.threshold 8192 in
/-- Every claimed test below invokes the same fixed physical normalizer. -/
theorem physicalRegressions : ∃D:Decider, ∃o:Fin D.k, ∃A e:Nat,
    let after := fun r k s h (tail:List Bool) y=>
      Decoder.At D o (Fields.word (sourceFile exampleGraph 0 r k s h ++ tail)) y
        (A*(measuredCost exampleGraph 0 r k s h+tail.length+1)^e)
    after 4097 (2^4096) 2049 (2^2048) [] (originalInput exampleGraph 0 5 4) ∧
    after 3 4 2 3 [] (originalInput exampleGraph 0 4 3) ∧
    after 0 0 0 0 [] (originalInput exampleGraph 0 0 0) ∧
    after 3 7 3 7 [] (originalInput exampleGraph 0 5 4) ∧
    after 8 4 9 3 [] (originalInput exampleGraph 0 4 3) ∧
    after 3 4 2 3 [false] (Fields.word []) := by
  obtain ⟨D,o,A,e,run⟩ := normalizer
  refine ⟨D,o,A,e,?_⟩
  dsimp only
  have hugeK : 2^4096 < 2^4097 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hugeH : 2^2048 < 2^2049 := Nat.pow_lt_pow_right (by decide) (by decide)
  have kLo : 5 ≤ 2^4096 := (show 5≤2^3 by decide).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hLo : 4 ≤ 2^2048 := (show 4≤2^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by decide))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [if_pos rfl,originalInput,show 4+1=5 by decide,min_eq_right kLo,min_eq_right hLo,min_self] using
      run exampleGraph 0 4097 (2^4096) 2049 (2^2048) [] hugeK hugeH
  · exact run exampleGraph 0 3 4 2 3 [] (by decide) (by decide)
  · exact run exampleGraph 0 0 0 0 0 [] (by decide) (by decide)
  · exact run exampleGraph 0 3 7 3 7 [] (by decide) (by decide)
  · exact run exampleGraph 0 8 4 9 3 [] (by decide) (by decide)
  · exact run exampleGraph 0 3 4 2 3 [false] (by decide) (by decide)

example : readPair [true,true] = none := by decide
example : readPair [false,true,false] = none := by decide
example : readPair (budgetField 8 4 ++ budgetField 9 3) = some (4,3) := by decide

end Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded.originalCollision
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded.budgetRoundTrip
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded.pairRoundTrip
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded.physicalRegressions

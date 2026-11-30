import Paper7.NativeValueContractionOriginal

/-! An ordinary membership test on the guessed original witness gates
the accepting paths of the same one-round O1 computation. Its timing
and the zero-extension of all unused witness bits are both charged. -/
noncomputable section
namespace Paper7.NativeValueOracle.Padding
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
attribute [local irreducible] Computes Prints OneRound

theorem gated {α:Type} (O:Input→ℕ) (std:CountCompiler.IsCount O)
    (s:α→Files.Word) (N:α→ℕ) (measured:Prints s (fun a=>tally (N a)))
    (response:Var N→Files.Word) (accept keep:Var N→Bool)
    (calls:OneRound (CountBits.oracle O) (fun a:Var N=>pair (s a.1) (List.ofFn a.2)) response)
    (after_:Computes response (fun a=>[accept a]))
    (admitted:Prints (fun a:Var N=>pair (s a.1) (List.ofFn a.2)) (fun a=>[keep a])):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧
      ∀a,F (Fields.word (s a))=Nat.card {y:Fin (N a)→Bool//(keep ⟨a,y⟩ && accept ⟨a,y⟩)=true}:=by
  let rs:=fun v:Var N=>pair [keep v] (response v)
  have whole:=OneRound.left_data O std admitted calls
  have p:=copy rs
  have end_:Prints rs (fun v=>[accept v]):=Capped.totalize (p.second.computes.then_ after_)
  have last_:Computes rs (fun v=>[keep v && accept v]):=by
    apply (NativeDfsLeaf.MaskFile.choose p.first end_ (constant rs [false])).computes.congr
    intro v;cases keep v <;>simp only [Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,if_true]
  exact count O std s N measured rs _ whole last_

end Paper7.NativeValueOracle.Padding
#print axioms Paper7.NativeValueOracle.Padding.gated

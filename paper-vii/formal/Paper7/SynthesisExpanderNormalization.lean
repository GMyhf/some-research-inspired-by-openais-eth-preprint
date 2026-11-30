import Paper7.SynthesisSemanticCompiler
import Paper7.DNNFExplicitCompactOriginal

/-! S2a on the particular uniformly printed, hard-pinned expander. The
exponential comparison is made with all existential shared DNNFs of the
same predicate on all independent signs. -/
namespace Paper7.Synthesis.Expander
open DNNF DNNF.Explicit Filter

/-- Even a size-only compiler for these actually printed descriptions fails. -/
theorem no_polynomial (C d:ℕ):∀ᶠm:ℕ in atTop,
    ∀(W:Type) [DecidableEq W] (g:ℕ) (D:DAG (Square (side m)⊕W) g), D.Decomp →
      (∀x,(∃y,D.sem (Sum.elim x y) D.root) ↔
        ((CompactFile.decode CompactFile.row (CompactFile.originalCircuit (side m))).bind
          (fun p=>(CircuitFile.execute (x ∘ Printed.vertex (side m)) p.1 []).head?))=some true) →
      C*((Printed.program (side m)).length+1)^d < g:=by
  have bound (m:ℕ):(Printed.program (side m)).length+1 ≤ (2*centralCoefficient)*((m+1)^2):=by
    have h:=Printed.program_size (side m)
    have one:1≤(m+1)^2:=Nat.one_le_pow _ _ (Nat.succ_pos m)
    dsimp [side,centralCoefficient] at *
    nlinarith
  filter_upwards [family_no_polynomial (C*2^d) d] with m lower
  intro W inst g D hd hc
  have same (x:Square (side m)→Bool):(∃y,D.sem (Sum.elim x y) D.root)↔
      PinnedCNF.modelCount (listFormula (side m) x)=1:=by
    rw [hc,CompactFile.actual_count,Printed.formula_count,listFormula_count]
  have price:=Nat.mul_le_mul_left C (Nat.pow_le_pow_left (bound m) d)
  have rearr: C*((2*centralCoefficient)*((m+1)^2))^d=
      (C*2^d)*(centralCoefficient*(m+1)^2)^d:=by rw [Nat.mul_assoc,Nat.mul_pow];ring
  exact (price.trans_eq rearr).trans_lt (lower W g D hd same)

theorem actual_file:
    CompactFile.Generates (CompactFile.binaryPrinter CompactFile.circuitPrinter)
      (CompactFile.outputPort CompactFile.circuitPrinter) CompactFile.originalCircuit:=
  CompactFile.generated_circuit

end Paper7.Synthesis.Expander
#print axioms Paper7.Synthesis.Expander.no_polynomial
#print axioms Paper7.Synthesis.Expander.actual_file

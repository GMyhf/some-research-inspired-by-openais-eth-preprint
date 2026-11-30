import Paper7.NativeRationalPrimeGraph

noncomputable section
namespace Paper7.NativeRationalPrimeStar
open NativeBinary NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

/-- Every leaf returns the complete signed numerator and positive denominator of one. -/
theorem leaf_ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,
      PrintsWithin D o f (fun M=>C*(M+1)^e) ∧
      ∀x:Input,Fields.bits (f x)=[false,false,true,false,false,true]:=by
  obtain ⟨D,o,f,C,e,run_,out⟩:=CircuitBlocks.Boundary.Emit.plain_plan .empty
    (literal [false,false,true,false,false,true]) (.constant 1) (.constant 0)
  refine ⟨D,o,f,C,e,run_,?_⟩
  intro x
  exact (out x (by exact Nat.zero_lt_one)).trans (literal_ ..)

theorem local_height (d:ℕ):
    (∀v:(graph d).V,∀σ:(graph d).E→Bool,
      ((graph d).lval v σ).num.natAbs≤2^d ∧ ((graph d).lval v σ).den≤2^d) ∧
    (∀v:(graph d).W,∀σ:(graph d).E→Bool,
      ((graph d).rval v σ).num.natAbs≤2^0 ∧ ((graph d).rval v σ).den≤2^0):=by
  constructor
  · intro _ σ
    exact center_height σ
  · intro _ _
    change (1:ℚ).num.natAbs≤2^0 ∧ (1:ℚ).den≤2^0
    norm_num

theorem original_star (d:ℕ) (large:3≤d):
    Nat.card (graph d).E=d ∧ Nat.card (graph d).V+Nat.card (graph d).W=d+1 ∧
      (∀v:(graph d).V,Nat.card {e:(graph d).E // (graph d).left e=v}=d) ∧
      (∀v:(graph d).W,Nat.card {e:(graph d).E // (graph d).right e=v}=1) ∧
      (graphFile d).length≤4*(d+1)^2 ∧
      2^(d-1)<d*(NativeNetwork.contraction (graph d)).den.size:=by
  refine ⟨Nat.card_fin d,?_,center_degree d,leaf_degree d,graphFile_bound d,graph_output_bits d large⟩
  change Nat.card (Fin 1)+Nat.card (Fin d)=d+1
  rw [Nat.card_fin,Nat.card_fin]
  omega

end Paper7.NativeRationalPrimeStar
#print axioms Paper7.NativeRationalPrimeStar.leaf_ordinary
#print axioms Paper7.NativeRationalPrimeStar.original_star

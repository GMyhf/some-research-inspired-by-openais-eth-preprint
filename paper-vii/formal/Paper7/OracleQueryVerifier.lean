import Paper7.OracleQueryBatch
import Paper7.OraclePostprocessDecision
import Paper7.CountingBitHome

/-! Polynomial batch queries and a genuine ordinary decision suffix
give a same-oracle #P verifier with precisely the original witness bits. -/
namespace Paper7.CircuitLanguages.Relativized.Batch
open ReductionLanguages Preparation

theorem verified (D : Decider) (out : Fin D.k) (A : Word→Bool)
    (requests : Input→List Word) (P B : ℕ→ℕ)
    (prep : Preparation.PrintsWithin D out (fun x=>source (requests x)) P)
    (size : ∀x,(Scratch.Map.records (requests x)).length≤B x.1)
    (p : PolyBound P) (b : PolyBound B) (U : ReductionLanguages.Verifier):
    ∃V : Complexity.Verifier A,∀x,Complexity.Accept A V.device x↔
      Accepts U.decider (answers A (requests x)):=by
  obtain ⟨C,e,printed⟩:=polynomial D out A requests P B prep size p b
  apply Postprocess.verifier U printed (B:=B)
  · intro x
    change ((requests x).map A).length≤B x.1
    rw [List.length_map]
    exact (query_cost (requests x)).2.trans (size x)
  · exact ⟨C,e,fun _=>le_rfl⟩
  · exact b

noncomputable def witnessCount (A : Word→Bool) (requests : Input→List Word)
    (U : Decider) (c d : ℕ) (x : Input):ℕ:=
  Nat.card {y : Fin (c*(x.1+1)^d)→Bool // Accepts U (answers A (requests (pair x y)))}

theorem counted (D : Decider) (out : Fin D.k) (A : Word→Bool)
    (requests : Input→List Word) (P B : ℕ→ℕ)
    (prep : Preparation.PrintsWithin D out (fun x=>source (requests x)) P)
    (size : ∀x,(Scratch.Map.records (requests x)).length≤B x.1)
    (p : PolyBound P) (b : PolyBound B) (U : ReductionLanguages.Verifier) (c d : ℕ):
    Complexity.SharpP A (witnessCount A requests U.decider c d):=by
  obtain ⟨V,accepts⟩:=verified D out A requests P B prep size p b U
  refine ⟨V,c,d,?_⟩;intro x
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun y=>(accepts (pair x y)).symm)

theorem paths_exact (D : Decider) (out : Fin D.k) (A : Word→Bool)
    (requests : Input→List Word) (P B : ℕ→ℕ)
    (prep : Preparation.PrintsWithin D out (fun x=>source (requests x)) P)
    (size : ∀x,(Scratch.Map.records (requests x)).length≤B x.1)
    (p : PolyBound P) (b : PolyBound B) (U : ReductionLanguages.Verifier) (c d : ℕ):
    ∃V : Complexity.Verifier A,∀x,
      Complexity.paths V c d x=witnessCount A requests U.decider c d x:=by
  obtain ⟨V,accepts⟩:=verified D out A requests P B prep size p b U
  refine ⟨V,?_⟩;intro x
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun y=>accepts (pair x y))

theorem outer_file (D : Decider) (out : Fin D.k) (A : Word→Bool)
    (requests : Input→List Word) (P B : ℕ→ℕ)
    (prep : Preparation.PrintsWithin D out (fun x=>source (requests x)) P)
    (size : ∀x,(Scratch.Map.records (requests x)).length≤B x.1)
    (p : PolyBound P) (b : PolyBound B) (U : ReductionLanguages.Verifier) (c d : ℕ):
    ∃m C e : ℕ,OutputHome.PrintsWithin (CountBits.device m)
      (Fin.last (Counter.Streams.T 13)) (CountBits.oracle (witnessCount A requests U.decider c d))
      (CountBits.file (witnessCount A requests U.decider c d) m) (fun n=>C*(n+1)^e):=
  CountBits.relative_file A _ (counted D out A requests P B prep size p b U c d)

#print axioms verified
#print axioms counted
#print axioms outer_file
end Paper7.CircuitLanguages.Relativized.Batch

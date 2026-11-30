import Paper7.NativeArithmeticThresholdPolynomial
import Paper7.WordMemoryAcceptedCount

/-! A concrete parsimonious width-three CNF query for the true physical
threshold verifier. All auxiliaries have exactly one extension. -/
namespace Paper7.NativeArithmeticFile.Threshold
open FinitePrecision WordSimulation GateClauses DefinitionalCNF
open scoped BigOperators

def query (w n : ℕ) (ps : List (Instruction w)) (N T : ℕ) :=acceptedFile (block w n ps N T) 0

theorem query_count (w n : ℕ) (ps : List (Instruction w)) (N T : ℕ) (hn : n+w≤N) (hg : ps.length≤N) :
    Nat.card {z : Fin (n+w+(block w n ps N T).gates)→Bool // Holds (query w n ps N T) z}=acceptingCount w n ps T := by
  rw [query,accepted_file_count]
  exact block_count w n ps N T hn hg

theorem query_size (w n : ℕ) (ps : List (Instruction w)) (N T : ℕ) :
    (query w n ps N T).length≤4*(block w n ps N T).gates+1 ∧
      ∀d∈query w n ps N T,d.length≤3:=accepted_file_size (block w n ps N T) 0

theorem weighted_query :
    ∃C e K d : ℕ,∀(w n : ℕ) (ps : List (Instruction w)) (N : ℕ), n+w≤N → ps.length≤N →
      Valid (NativeBoolean.Evaluation.base (n+w)) ps →
      ∀f : (Fin n→Bool)→FinitePrecision.Word w,(∀x y,value w n ps x y=f x) →
      let T:=C*(N+1)^e
      Nat.card {z : Fin (n+w+(block w n ps N T).gates)→Bool // Holds (query w n ps N T) z}=∑x,(f x).val ∧
      (Nat.card {z : Fin (n+w+(block w n ps N T).gates)→Bool // Holds (query w n ps N T) z}:FinitePrecision.Word w)=∑x,f x ∧
      (block w n ps N T).gates≤K*(N+1)^d ∧
      (query w n ps N T).length≤4*K*(N+1)^d+1 ∧
      ∀c∈query w n ps N T,c.length≤3 := by
  obtain ⟨C,e,counting⟩:=weighted_uniform
  obtain ⟨K,d,size⟩:=uniform_size C e
  refine ⟨C,e,K,d,?_⟩
  intro w n ps N hn hg valid f meaning
  obtain ⟨exact_,residue⟩:=counting w n ps N hn hg valid f meaning
  have gates:=size w n ps N hn hg
  have shape:=query_size w n ps N (C*(N+1)^e)
  dsimp only
  rw [query_count w n ps N _ hn hg]
  exact ⟨exact_,residue,gates,by nlinarith only [shape.1,gates],shape.2⟩

#print axioms weighted_query
end Paper7.NativeArithmeticFile.Threshold

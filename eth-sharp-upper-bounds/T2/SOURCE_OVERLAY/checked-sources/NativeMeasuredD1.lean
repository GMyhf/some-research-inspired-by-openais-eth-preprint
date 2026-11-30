import NativeVertexCall

/-! Exact CP74 D1 execution with the actual compact grouped local
dispatcher. Mathematical construction/payment of the static compact
network from a raw CNF, and global degree scheduling, are separate. -/
noncomputable section
namespace SharpETH.Compact.NativeVertexCall
open Paper7
open NativeDfsActive NativeDfsActive.History NativeDfsActive.History.Raw
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open PermissionCoordinateInput

theorem measured_d1 (c : Nat) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A e K B b : Nat,
      ∀ (a : NativeDfsActive.History.Raw.Input)
        (f : Fin (a.g.V+a.g.H)→List Bool→Jet a.g.p a.g.ell) (q : Nat),
      Layout a.g f q →
      a.job=localJob a.g f →
      0 < a.g.ell → a.g.p ≤ c*(a.g.E+1) →
      let P := A*(a.g.E+a.g.ell+declarationSize a.g+1)^e
      let U := B*(inputCap a.g+1)^b
      ∃t : Nat,
        (t : ℝ) ≤ (P : ℝ)*(((2^q+1)*U : Nat)+1 : ℝ)*
          (2 : ℝ)^((K : ℝ)*CircuitBlocks.fee a.g.E (maximum a.g)) ∧
        FileCall.Returns Z o (Fields.word a.source)
          (Fields.word (words a.g.p a.g.ell (finiteReads a.g.p a.g.ell a.job.original)))
          t (P+4096*U) := by
  obtain ⟨D,o,B,b,local_⟩ := actual_valid
  obtain ⟨Z,z,A,e,K,run⟩ := actual_base_file D o c
  refine ⟨Z,z,A,e,K,B,b,?_⟩
  intro a f q L same ell cap
  let U := B*(inputCap a.g+1)^b
  have ready : a.job.valid D o ((2^q+1)*U) U := by
    rw [same]
    exact local_ a.g f q L
  have native := run a ((2^q+1)*U) U ell cap ready
  simpa only [Nat.cast_add,Nat.cast_one] using native

#print axioms measured_d1
end SharpETH.Compact.NativeVertexCall

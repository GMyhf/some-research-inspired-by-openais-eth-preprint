import Paper7.AlgebraNativePublicFamily
import Paper7.AlgebraNativeSignClauses

/-! Public scalar recovery of every ordinary signed CNF on one physical
incidence graph. Its terminal is proved integral with the actual model
count residue; no terminal correctness or integrality premise is used. -/
namespace Paper7.NativePublicCNF
open NativeNetwork NativeShadow NativeShadow.Frozen NativePublicFamily NativeSigns
open DefinitionalCNF CNFCloning MvPolynomial Finset
open scoped BigOperators Classical

variable {S B R V : Type} [CommRing S] [CommRing B] [CommRing R] [Algebra ℚ R]
  [Algebra TruncatedProbeMenu.Base B] [Fintype V] {I : Type} [Fintype I]
  (D : Order S B R) (F : CNF V) (G : Frozen S (NativeSigns.net (A:=B) F))
  (b : Module.Basis I TruncatedProbeMenu.Base B)

def input (s : FixedClause.Signs F) : MvPolynomial (Position F) B →+* B :=
  MvPolynomial.eval (fun i => (NativeSigns.raw F i s : B))

noncomputable def terminal (p : ℕ) (s : FixedClause.Signs F) : B :=
  NativePublicFamily.terminal D G b (fun s => input F s) p s

noncomputable def factor (p : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice p t)
    (g : Fin 64) (s : FixedClause.Signs F) : B :=
  NativePublicFamily.factor D G b (fun s => input F s) p t j β g s

omit [Algebra TruncatedProbeMenu.Base B] in
theorem root_count (s : FixedClause.Signs F) :
    contraction (NativeNetwork.revalue (input F s) (NativeSigns.net (A:=B) F)) =
      (Fintype.card {z : V→Bool // Holds (FixedClause.repaint F s) z} : B) := by
  rw [NativeNetwork.revalue_contraction]
  exact NativeSigns.actual_count F s

theorem expanded (p : ℕ) (s : FixedClause.Signs F) :
    D.embed (terminal D F G b p s) =
      ∑ t : G.Point, ∑ j : G.Probe, ∑ β : G.Choice p t,
        NativePublicFamily.weight D G t j * ∏ g : Fin 64, D.embed (factor D F G b p t j β g s) :=
  (NativePublicFamily.original D G b (fun s => input F s) p).1 s

theorem original_word (p : ℕ) (s : FixedClause.Signs F) :
    NativeWords.reduce B (p+1) (terminal D F G b p s) =
      (Fintype.card {z : V→Bool // Holds (FixedClause.repaint F s) z} : NativeWords.Word B (p+1)) := by
  have h := (NativePublicFamily.original D G b (fun s => input F s) p).2.1 s
  rw [root_count,map_natCast] at h
  exact h

theorem original_residue {H : Type} [CommRing H] (ψ : B →+* H) (two : (2:H)=0)
    (p : ℕ) (s : FixedClause.Signs F) :
    ψ (terminal D F G b p s) =
      (Fintype.card {z : V→Bool // Holds (FixedClause.repaint F s) z} : H) := by
  have h := (NativePublicFamily.original D G b (fun s => input F s) p).2.2 H ψ two s
  rw [root_count,map_natCast] at h
  exact h

#print axioms root_count
#print axioms expanded
#print axioms original_word
#print axioms original_residue
end Paper7.NativePublicCNF

import Paper7.ReductionVerifierModel

/-! Standard counting functions use exactly polynomially many binary
witness positions and a genuine polynomial-time two-track verifier. -/
namespace Paper7.ReductionLanguages

noncomputable def paths (V : Verifier) (c d : ℕ) (x : Input):ℕ:=
  Nat.card {y : Fin (c*(x.1+1)^d)→Bool // Accepts V.decider (pair x y)}

def SharpP (f : Input→ℕ):Prop:=∃V : Verifier,∃c d : ℕ,∀x,f x=paths V c d x

theorem paths_sharp (V : Verifier) (c d : ℕ) : SharpP (paths V c d):=⟨V,c,d,fun _=>rfl⟩

#print axioms paths_sharp
end Paper7.ReductionLanguages

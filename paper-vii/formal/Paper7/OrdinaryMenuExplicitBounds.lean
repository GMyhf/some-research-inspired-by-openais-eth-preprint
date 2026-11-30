import Paper7.OrdinaryMenuExplicitOneCount

/-! The compact signed formula's original polynomial clock contains every
input produced by the parsimonious lower reduction when its cap is at least
the input length. The upper reader itself also permits constant bounds. -/
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit
open NativeDfsControl.Files NativeValueOracle
def bounded (C e:ℕ) (F:Formula) : Prop := F.n≤C*((CNFPad.raw F).length+1)^e
theorem covered {C e:ℕ} (co:0<C) (exp:0<e) (p:Formula) (names:p.n≤(CNFPad.raw p).length) : bounded C e p :=
  (names.trans (Nat.le_succ _)).trans ((Nat.le_self_pow (Nat.ne_of_gt exp) _).trans (Nat.le_mul_of_pos_left _ co))

#print axioms covered
end Paper7.OrdinaryMenuPublic.LiteralFiles.Explicit

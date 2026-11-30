import Paper7.AlgebraPermissionAtomicRowValues

/-! Printed subexpressions for a sparse row, with the number of nodes,
maximum word width and correctness read from the expressions themselves. -/
namespace Paper7.AtomicRowCode
open FinitePrecision AtomicProgram AtomicHistory AtomicSpan AtomicParts AtomicCode AtomicRowValues AtomicNecessity
variable {I:Type} [DecidableEq I] {w:I→ℕ} {c:ℕ} {L:List ℕ} {p:ℕ}
structure Works (code:Code w c L p) (f:Cube w→ℕ) (n W:ℕ):Prop where
  safe:code.safe
  value:∀x,code.eval x=(f x:Word p)
  nodes:code.nodes≤n
  peak:code.peak≤W

def budget (s:List (Bit w)) (L:List ℕ):ℕ:=s.length*(L.length+12)+1

def residual (s:List (Bit w)) (c:ℕ) (L:List ℕ) (p:ℕ) (hp:0<p):Code w c L p:=
  .bin .sub (.lit L p hp (scale_ L.sum c s)) (compile c L p hp s).missing

theorem residual_trace (s:List (Bit w)) (ns:s.Nodup) (c:ℕ) (L:List ℕ) (p W:ℕ) (hp:0<p)
    (bound:∀b∈s,w b.1≤W):Works (residual s c L p hp) (difference_ L.sum c s) (budget s L+2) (p+W):=by
  have parts:=AtomicParts.trace s c L p W hp bound
  refine ⟨⟨trivial,parts.dOk⟩,?_,?_,?_⟩
  · intro x
    change (scale_ L.sum c s:Word p)-(compile c L p hp s).missing.eval x=_
    rw [parts.dEval]
    exact (Nat.cast_sub (room L.sum c s ns x)).symm
  · change 1+(compile c L p hp s).missing.nodes+1≤_
    have n:=parts.dNodes;dsimp [budget];omega
  · change max p (max p (compile c L p hp s).missing.peak)≤_
    have n:=parts.dPeak;omega

def remainder (s:List (Bit w)) (c:ℕ) (L:List ℕ) (p:ℕ) (hp:0<p):Code w c L p:=
  let h:=mu L.sum c s.toFinset
  if real:0<h then .resize p hp (residual s c L h real) else .lit L p hp 0

theorem remainder_trace (s:List (Bit w)) (ns:s.Nodup) (c:ℕ) (L:List ℕ) (p W:ℕ) (hp:0<p)
    (small:mu L.sum c s.toFinset<p) (bound:∀b∈s,w b.1≤W):Works (remainder s c L p hp)
      (fun x=>difference_ L.sum c s x%scale_ L.sum c s) (budget s L+3) (p+W):=by
  let h:=mu L.sum c s.toFinset
  by_cases real:0<h
  · rw [remainder,dif_pos real]
    have Z:=residual_trace s ns c L h W real bound
    refine ⟨Z.safe,?_,?_,?_⟩
    · intro x
      change (((residual s c L h real).eval x).val:Word p)=_
      rw [Z.value,ZMod.val_natCast];rfl
    · change (residual s c L h real).nodes+1≤_;have n:=Z.nodes;omega
    · change max p (residual s c L h real).peak≤_;have n:=Z.peak;change h<p at small;omega
  · rw [remainder,dif_neg real]
    have z:mu L.sum c s.toFinset=0:=by change h=0;omega
    refine ⟨trivial,?_,?_,?_⟩
    · intro x;simp only [Code.eval,scale_,z,pow_zero,Nat.mod_one]
    · change 1≤_;omega
    · change p≤_;omega

def marked (s:List (Bit w)) (c:ℕ) (L:List ℕ) (p:ℕ) (hp:0<p):Code w c L p:=
  .bin .mul (.bin .sub (residual s c L p hp) (remainder s c L p hp)) (compile c L p hp s).low

theorem marked_trace (s:List (Bit w)) (ns:s.Nodup) (c:ℕ) (L:List ℕ) (p W:ℕ) (hp:0<p)
    (small:mu L.sum c s.toFinset<p) (bound:∀b∈s,w b.1≤W):
    Works (marked s c L p hp) (fun x=>scale_ L.sum c s*(flag s.toFinset x).toNat) (3*budget s L+7) (p+W):=by
  have F:=residual_trace s ns c L p W hp bound
  have R:=remainder_trace s ns c L p W hp small bound
  have V:=AtomicParts.trace s c L p W hp bound
  refine ⟨⟨⟨F.safe,R.safe⟩,V.lOk⟩,?_,?_,?_⟩
  · intro x
    change ((residual s c L p hp).eval x-(remainder s c L p hp).eval x)*(compile c L p hp s).low.eval x=_
    rw [F.value,R.value,V.lEval,←Nat.cast_sub (Nat.mod_le ..),←Nat.cast_mul,contribution _ _ _ ns]
  · change (residual s c L p hp).nodes+(remainder s c L p hp).nodes+1+(compile c L p hp s).low.nodes+1≤_
    have a:=F.nodes;have b:=R.nodes;have d: (compile c L p hp s).low.nodes≤budget s L:=V.lNodes;omega
  · change max p (max (max p (max (residual s c L p hp).peak (remainder s c L p hp).peak)) (compile c L p hp s).low.peak)≤_
    have a:=F.peak;have b:=R.peak;have d:=V.lPeak;omega

#print axioms marked_trace
end Paper7.AtomicRowCode

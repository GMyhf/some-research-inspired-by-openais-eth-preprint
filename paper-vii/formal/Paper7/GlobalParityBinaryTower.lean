import Paper7.GlobalParityQuadraticTrace
import Paper7.GlobalParityQuadraticCoordinates

/-! A deterministic binary field of every power-of-two binary dimension.
The distinguished element has ordinary absolute trace one at every stage.
Its coordinates and all four bilinear products are explicit. -/
noncomputable section
namespace Paper7.GlobalParityBinaryTower
open GlobalParityBinaryQuadratic GlobalParityQuadraticTrace
open scoped Classical
structure Stage (d:ℕ) where
  K:Type
  [fld:Field K]
  [alg:Algebra F K]
  [finite:FiniteDimensional F K]
  coords:K≃ₗ[F](Fin d→F)
  pivot:K
  binary:∀x:K,x+x=0
  trace_one:Algebra.trace F K pivot=1
  artin:∀x:K,Algebra.trace F K (x^2+x)=0
attribute [instance] Stage.fld Stage.alg Stage.finite
def ground:Stage 1 where
  K:=F
  coords:=GlobalParityQuadraticCoordinates.base
  pivot:=1
  binary x:=by fin_cases x <;> decide
  trace_one:=Algebra.trace_self_apply _
  artin x:=by rw [Algebra.trace_self_apply];fin_cases x <;> decide
def extend (S:Stage d):Stage (d+d):=by
  letI : Field (Q S.pivot):=field S.binary (Algebra.trace F S.K) S.pivot S.trace_one S.artin
  letI : FiniteDimensional F (Q S.pivot):=Module.Finite.trans S.K _
  exact {
    K:=Q S.pivot
    coords:=GlobalParityQuadraticCoordinates.pair S.coords
    pivot:=next
    binary:=lifted_binary S.binary
    trace_one:=(absolute S.binary next).trans S.trace_one
    artin:=fun z=>(absolute S.binary (z^2+z)).trans (lifted_trace S.binary (Algebra.trace F S.K) S.artin z)
  }
def width:ℕ→ℕ
  | 0=>1
  | i+1=>width i+width i
def tower:(i:ℕ)→Stage (width i)
  | 0=>ground
  | i+1=>extend (tower i)
theorem dimension (i:ℕ):width i=2^i:=by induction i with | zero=>rfl | succ i ih=>rw [width,ih,pow_succ];omega
instance (S:Stage d):Fintype S.K:=Fintype.ofEquiv (Fin d→F) S.coords.toEquiv.symm
theorem cardinal (S:Stage d):Fintype.card S.K=2^d:=by rw [Fintype.card_congr S.coords.toEquiv];simp
theorem rank_ (S:Stage d):Module.finrank F S.K=d:=by rw [S.coords.finrank_eq,Module.finrank_fin_fun]
def level (n:ℕ):=Nat.clog 2 n
theorem widths (n:ℕ) (pos:0<n):n≤width (level n) ∧ width (level n)<2*n:=by
  rw [dimension];refine ⟨Nat.le_pow_clog (by decide) n,?_⟩
  cases ct:level n with
  | zero=>simp only [pow_zero];omega
  | succ k=>
    have lt:k<Nat.clog 2 n:=by change k<level n;omega
    have bound:2^k<n:=(Nat.lt_clog_iff_pow_lt (by decide)).mp lt
    rw [pow_succ];omega
#print axioms extend
#print axioms cardinal
#print axioms widths
end Paper7.GlobalParityBinaryTower
end

import Paper7.GlobalTaylorLogarithms
import Paper7.GlobalTaylorPath
import Paper7.GlobalTaylorCircuit
import Mathlib.Data.Real.Sqrt

/-! The same explicitly built circuit applies to all slot choices.
An adaptive run exposes its actual selected instructions. A source-level
price inequality follows when that common circuit fits the original tests;
the two time corollaries charge precisely their respective resources. -/
noncomputable section
namespace Paper7.GlobalTaylor.Path
open SharedCircuit GlobalSlot NumericalPrecision Dyadic Budget
open scoped Classical
variable {I J A B:Type} [Fintype J]

def report (x:I→ℚ) (c:Code I B 0):Option ℚ:=(exec x c .empty).map fun t=>run x t.prog t.port

omit [Fintype J] in
theorem selected (c:Code I B 0) (s:J↪I) (block:I→J) (h b:ℕ) (u:J→Bool)
    (cert:Certified b c .empty) (good:legal 0 (drive 0 c .empty).prog)
    (scale_:max 1 b+padicValNat 2 (Q (drive 0 c .empty).prog)≤h):
    let t:=drive 0 c .empty
    let x:=sparse s block (fun _=>h) u
    report x c=some (run x t.prog t.port):=by
  have f:=frozen c .empty (direction s block u) h b cert good scale_
  rw [sparse_direction] at f;dsimp only [report];rw [f];rfl

theorem adaptive_circuit (c:Code I B 0) (select:A→J↪I) (block:I→J) (hb:∀a j,block (select a j)=j)
    (T:A→ℤ) (H b h p:ℕ) (height:∀a,|(T a:ℚ)|≤H) (dpos:0<Fintype.card J)
    (cert:Certified b c .empty) (good:legal 0 (drive 0 c .empty).prog)
    (scale_:Budget.scale (Q (drive 0 c .empty).prog) (R (drive 0 c .empty).prog) (Fintype.card J) H b≤h)
    (guard:Fintype.card J*h+threshold (Q (drive 0 c .empty).prog) (R (drive 0 c .empty).prog) (Fintype.card J) H≤p)
    (samples:∀a u,∃y,report (sparse (select a) block (fun _=>h) u) c=some y ∧ Error rational p y (targetCorner (fun _:J=>h) (T a:ℚ) u)):
    let t:=drive 0 c .empty
    let C:=CircuitRows.circuit (Fintype.card J) t.prog t.port
    C.gates≤3*t.n*(Fintype.card J+1)^2 ∧ ∀a,SlotCoeff (select a) (C.evalMap MvPolynomial.C MvPolynomial.X ())=(T a:ℚ):=by
  let t:=drive 0 c .empty;let d:=Fintype.card J;let q:=Q t.prog;let r:=R t.prog;let e:=padicValNat 2 q;let k:=threshold q r d H
  have pos:=products t.prog
  have r1:1≤r:=by change 1≤2*prodL t.prog;linarith [pos.2]
  have big:max (k+(d+1)*e) (b+e)≤h:=scale_
  have small:1≤k:=threshold_pos ..;have mult:e≤(d+1)*e:=Nat.le_mul_of_pos_left e (by omega)
  have radius:max 1 b+e≤h:=by omega
  refine ⟨CircuitRows.cost _ _ _,?_⟩
  intro a;rw [CircuitRows.formal dpos _ _ good]
  apply operand_exact _ good _ (select a) block (hb a) (T a) H (height a) k h p dpos small (enough q r d H r1) (le_trans (le_max_left ..) big) guard
  intro u;obtain ⟨y,machine,valid⟩:=samples a u
  rw [selected c (select a) block h b u cert good radius] at machine
  exact Option.some.inj machine ▸ valid

def Price (select:A→J↪I) (T:A→ℤ) (L:ℕ):Prop:=∀C:TreeDescent.Circuit ℚ I Unit,
    (∀a,SlotCoeff (select a) (C.evalMap MvPolynomial.C MvPolynomial.X ())=(T a:ℚ))→L≤C.gates

theorem structural (c:Code I B 0) (select:A→J↪I) (block:I→J) (hb:∀a j,block (select a j)=j)
    (T:A→ℤ) (b h p L:ℕ) (height:∀a,|(T a:ℚ)|≤1) (dpos:0<Fintype.card J) (lower:Price select T L)
    (cert:Certified b c .empty) (good:legal 0 (drive 0 c .empty).prog) (guard:(Fintype.card J+1)*h≤p)
    (samples:∀a u,∃y,report (sparse (select a) block (fun _=>h) u) c=some y ∧ Error rational p y (targetCorner (fun _:J=>h) (T a:ℚ) u)):
    let t:=drive 0 c .empty;let d:=Fintype.card J
    L≤3*t.n*(d+1)^2 ∨ h≤2*(d+1)*digits (Q t.prog) (R t.prog)+b+2:=by
  let t:=drive 0 c .empty;let d:=Fintype.card J;let q:=Q t.prog;let r:=R t.prog
  by_cases sc:Budget.scale q r d 1 b≤h
  · have k:threshold q r d 1≤h:=by exact (Nat.le_add_right _ _).trans ((le_max_left ..).trans sc)
    have paid:d*h+threshold q r d 1≤p:=by nlinarith only [guard,k]
    have found:=adaptive_circuit c select block hb T 1 b h p (by simpa using height) dpos cert good sc paid samples
    exact Or.inl ((lower _ found.2).trans found.1)
  · have small:=scale_small q r d 1 b (products t.prog).1
    rw [show (1+1:ℕ).size=2 from Nat.size_pow (n:=1)] at small
    exact Or.inr ((Nat.le_of_lt (Nat.lt_of_not_ge sc)).trans small)

theorem cumulative_time {n d z b h L T:ℕ} (positive:1≤T) (steps:n≤T) (repr:z≤T) (observe:b≤T)
    (resource:L≤3*n*(d+1)^2 ∨ h≤2*(d+1)*z+b+2):
    L≤3*T*(d+1)^2 ∨ h≤5*(d+1)*T:=by
  rcases resource with low|high
  · exact Or.inl (low.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ steps)))
  · exact Or.inr (by nlinarith [Nat.mul_le_mul_left (2*(d+1)) repr])

theorem width_time {n d z B b h L T:ℕ} (steps:n≤T) (width:B≤T) (observe:b≤T) (coded:z≤n*(4*B+3)+3)
    (resource:L≤3*n*(d+1)^2 ∨ h≤2*(d+1)*z+b+2):
    L≤3*T*(d+1)^2 ∨ h≤24*(d+1)*(T+1)^2:=by
  rcases resource with low|high
  · exact Or.inl (low.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ steps)))
  · have bound:z≤T*(4*T+3)+3:=coded.trans (Nat.add_le_add_right (Nat.mul_le_mul steps (by omega)) _)
    exact Or.inr (by nlinarith [Nat.mul_le_mul_left (2*(d+1)) bound])

theorem time_min {h L d T:ℕ} (resource:L≤3*T*(d+1)^2 ∨ h≤5*(d+1)*T):
    min ((L:ℝ)/(3*((d:ℝ)+1)^2)) ((h:ℝ)/(5*((d:ℝ)+1)))≤T:=by
  rcases resource with lo|hi
  · apply (min_le_left ..).trans;apply (div_le_iff₀ (by positivity)).mpr;exact_mod_cast (by nlinarith only [lo] : L≤T*(3*(d+1)^2))
  · apply (min_le_right ..).trans;apply (div_le_iff₀ (by positivity)).mpr;exact_mod_cast (by nlinarith only [hi] : h≤T*(5*(d+1)))

theorem sqrt_time {h L d T:ℕ} (resource:L≤3*T*(d+1)^2 ∨ h≤24*(d+1)*(T+1)^2):
    min ((L:ℝ)/(3*((d:ℝ)+1)^2)) (Real.sqrt ((h:ℝ)/(24*((d:ℝ)+1))))≤T+1:=by
  rcases resource with lo|hi
  · have h':(L:ℝ)/(3*((d:ℝ)+1)^2)≤T:=by apply (div_le_iff₀ (by positivity)).mpr;exact_mod_cast (by nlinarith only [lo] : L≤T*(3*(d+1)^2))
    exact (min_le_left ..).trans (by linarith)
  · apply (min_le_right ..).trans;apply (Real.sqrt_le_iff).mpr;refine ⟨by positivity,?_⟩
    apply (div_le_iff₀ (by positivity)).mpr;exact_mod_cast (by nlinarith only [hi] : h≤(T+1)^2*(24*(d+1)))

theorem full_word {p d h time:ℕ} (required:p≤time) (precision:(d+1)*h≤p):(d+1)*h≤time:=precision.trans required

end Paper7.GlobalTaylor.Path
#print axioms Paper7.GlobalTaylor.Path.structural
#print axioms Paper7.GlobalTaylor.Path.cumulative_time
#print axioms Paper7.GlobalTaylor.Path.sqrt_time

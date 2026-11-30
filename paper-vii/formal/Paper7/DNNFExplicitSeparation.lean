import Paper7.DNNFExplicitCNF
import Paper7.DNNFExplicitCuts
import Paper7.NormalBarrierMatching
import Mathlib.Analysis.SpecificLimits.Normed

/-! The uniform modular graph, its actual printed CNF, and all existential
shared DNNFs are linked without assuming expansion or choosing a graph. -/
namespace Paper7.DNNF.Explicit
open Filter

def separationScale : ℕ := 540*((1+20^2)*20)
noncomputable def separationBase : ℝ := 2^21/(2^21-1)

theorem separationScale_pos : 0<separationScale := by decide
theorem separationBase_gt : 1<separationBase := by norm_num [separationBase]

theorem square_card (N : ℕ) [NeZero N] : Fintype.card (Square N)=N*N := by
  simp [Square]

theorem explicit_exponential (N : ℕ) [NeZero N] (hn : 2≤N*N)
    {W : Type} [DecidableEq W] {g : ℕ} (D : DAG (Square N⊕W) g)
    (decomp : D.Decomp)
    (correct : ∀x,(∃y,D.sem (Sum.elim x y) D.root)↔
      PinnedCNF.modelCount (listFormula N x)=1) :
    separationBase^(N*N/separationScale)≤3*(g:ℝ)+1 := by
  classical
  have pos (x) : (∃y,D.sem (Sum.elim x y) D.root)↔(graph N).pos x:=by
    rw [correct,listFormula_count]
    split_ifs <;> simp_all
  have h:=((graph N).existential_exponential D decomp pos
    (by simpa only [square_card] using hn) 20 540 (by decide) (by decide)
    (graph_degree N) (fun S h=>graph_expands S h)).2
  simpa only [separationBase,separationScale,square_card] using h

theorem explicit_matching (N : ℕ) [NeZero N] (S : Finset (Square N))
    (balanced : Balanced (N*N) S) :
    ∃M : NormalBarrier.Crossing.Matching (graph N) S,
      N*N≤453600*M.edges.card := by
  obtain ⟨M,h⟩:=NormalBarrier.Crossing.induced_matching (graph N) 20 (graph_degree N) S
  have expand:=graph_expands S (by simpa only [square_card] using balanced)
  rw [square_card] at expand
  refine ⟨M,?_⟩
  norm_num at h
  omega

def side (m : ℕ) := separationScale*(m+1)
def centralCoefficient : ℕ := 70*separationScale^2+1

instance side_nonzero (m : ℕ) : NeZero (side m) :=
  ⟨ne_of_gt (Nat.mul_pos separationScale_pos (Nat.succ_pos m))⟩

theorem side_ge (m : ℕ) : 2≤side m := by
  have scale:2≤separationScale:=by decide
  unfold side
  nlinarith

theorem side_exponent (m : ℕ) : m+1≤side m*side m/separationScale := by
  rw [Nat.le_div_iff_mul_le separationScale_pos]
  have hs:1≤side m:=(by omega : 1≤2).trans (side_ge m)
  calc
    (m+1)*separationScale=side m:=by simp [side,Nat.mul_comm]
    _≤side m*side m:=by nlinarith

theorem family_central (m : ℕ) :
    (listProgram (side m)).length≤centralCoefficient*(m+1)^2 := by
  have h:=listProgram_size (side m)
  have one:1≤(m+1)^2:=Nat.one_le_pow _ _ (Nat.succ_pos m)
  dsimp [centralCoefficient,side] at *
  nlinarith

theorem family_exponential (m : ℕ) {W : Type} [DecidableEq W] {g : ℕ}
    (D : DAG (Square (side m)⊕W) g) (decomp : D.Decomp)
    (correct : ∀x,(∃y,D.sem (Sum.elim x y) D.root)↔
      PinnedCNF.modelCount (listFormula (side m) x)=1) :
    separationBase^(m+1)≤3*(g:ℝ)+1 := by
  have hn:=side_ge m
  exact (pow_le_pow_right₀ separationBase_gt.le (side_exponent m)).trans
    (explicit_exponential (side m) (by nlinarith) D decomp correct)

theorem family_no_polynomial (C d : ℕ) :
    ∀ᶠm : ℕ in atTop,∀(W : Type) [DecidableEq W] (g : ℕ)
      (D : DAG (Square (side m)⊕W) g), D.Decomp→
      (∀x,(∃y,D.sem (Sum.elim x y) D.root)↔
        PinnedCNF.modelCount (listFormula (side m) x)=1)→
      C*(centralCoefficient*(m+1)^2)^d<g := by
  let M:=3*C*centralCoefficient^d+1
  have hM:0<(M:ℝ):=by dsimp [M];positivity
  have small:=((tendsto_pow_const_div_const_pow_of_one_lt (2*d) separationBase_gt).comp
    (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds (one_div_pos.mpr hM))
  filter_upwards [small] with m hs
  intro W _ g D hd hc
  by_contra! cap
  have hp:0<separationBase^(m+1):=pow_pos (lt_trans zero_lt_one separationBase_gt) _
  have strict:=(div_lt_div_iff₀ hp hM).mp hs
  have power:1≤(m+1)^(2*d):=Nat.one_le_pow _ _ (Nat.succ_pos m)
  have cap':3*g+1≤M*(m+1)^(2*d):=by
    have bound:=Nat.mul_le_mul_left 3 cap
    rw [Nat.mul_pow,←Nat.pow_mul] at bound
    dsimp [M]
    nlinarith
  have real:3*(g:ℝ)+1≤(M:ℝ)*((m+1:ℕ):ℝ)^(2*d):=by exact_mod_cast cap'
  have lower:=family_exponential m D hd hc
  change ((m+1:ℕ):ℝ)^(2*d)*(M:ℝ)<1*separationBase^(m+1) at strict
  nlinarith

#print axioms explicit_exponential
#print axioms explicit_matching
#print axioms family_no_polynomial
end Paper7.DNNF.Explicit

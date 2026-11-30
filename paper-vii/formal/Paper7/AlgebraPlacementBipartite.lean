import Paper7.AlgebraPlacementSplit
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Explicit complete bipartite P5 placements with 4b binary wires per
color edge. The true state sum, distinguished whole-incidence split,
source size and root activation are simultaneous. -/

namespace Paper7.Placement

open CanonicalLift Filtered

def halves (A : Type*) : A⊕A ≃ Bool×A where
  toFun := Sum.elim (fun a => (false,a)) (fun a => (true,a))
  invFun p := if p.1 then .inr p.2 else .inl p.2
  left_inv x := by cases x <;> rfl
  right_inv := by rintro ⟨b,a⟩; cases b <;> rfl

def regroup (n w h : ℕ) (e : n*w=h*2) : Fin n×Fin w ≃ Fin h×Bool :=
  ((finProdFinEquiv.trans (finCongr e)).trans finProdFinEquiv.symm).trans ((Equiv.refl _).prodCongr finTwoEquiv)

def rootActive (M : ℕ) := M ⌈/⌉ (Nat.sqrt (Nat.clog 2 M))<M

theorem active_of_sixteen {M : ℕ} (hm : 16≤M) : rootActive M := by
  have hclog : 4≤Nat.clog 2 M := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (by omega)
  have hr : 2≤Nat.sqrt (Nat.clog 2 M) := Nat.le_sqrt.mpr hclog
  apply lt_of_le_of_lt _ (show M-1<M by omega)
  apply (ceilDiv_le_iff_le_mul (by omega : 0<Nat.sqrt (Nat.clog 2 M))).mpr
  exact (show M≤(M-1)*2 by omega).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (M-1) hr)

theorem degree_real {d M : ℕ} (h : d^10≤M^9) : (d:ℝ)≤(M:ℝ)^(9/10:ℝ) := by
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0:ℝ)<10)).mp
  rw [←Real.rpow_mul (Nat.cast_nonneg M)]
  norm_num
  exact_mod_cast h

theorem retained_precision {p M : ℕ} (hm : 0<M) (hermite bound depthParam : ℕ) :
    p<p+8*hermite*bound+8*M*(depthParam+1) := by
  have hh : 0<8*M*(depthParam+1) := by positivity
  omega

namespace Bipartite

def g (n : ℕ) := n+n
def h (b n : ℕ) := b*g n
def V (n : ℕ) := Bool×Fin (g n)
abbrev CEdge (n : ℕ) := Fin (g n)×Fin (g n)
abbrev Wire (b n : ℕ) := CEdge n×Fin (4*b)
abbrev Port (b n : ℕ) := Fin (g n)×Fin (4*b)
instance (n : ℕ) : Fintype (V n) := inferInstanceAs (Fintype (Bool×Fin (g n)))
instance (n : ℕ) : DecidableEq (V n) := inferInstanceAs (DecidableEq (Bool×Fin (g n)))

def wire (b n : ℕ) (v : V n) (p : Port b n) : Wire b n :=
  if v.1 then ((p.1,v.2),p.2) else ((v.2,p.1),p.2)

theorem edge_ends (b n : ℕ) (i j : Fin (g n)) (k : Fin (4*b)) :
    wire b n (false,i) (j,k)=((i,j),k) ∧ wire b n (true,j) (i,k)=((i,j),k) := ⟨rfl,rfl⟩

theorem cover (b n : ℕ) (e : Wire b n) : ∃v p,wire b n v p=e :=
  ⟨(false,e.1.1),(e.1.2,e.2),rfl⟩

def split (b n : ℕ) : Split (Fin (g n)) (Fin n) (4*b) (h b n) where
  side := finSumFinEquiv.symm.trans (halves _)
  index := regroup n (4*b) (h b n) (by dsimp [h,g]; ring)

def star (n : ℕ) (hn : 0<n) : V n := (false,⟨0,by dsimp [g]; omega⟩)

def weights (b n : ℕ) (hn : 0<n) (v : V n) (p : Port b n) :=
  if v=star n hn then (split b n).weights p else 0

def size (b n : ℕ) := 4*b*(g n)^2

theorem cardinalities (b n : ℕ) :
    Fintype.card (V n)=2*g n ∧ Fintype.card (Wire b n)=size b n ∧
    Fintype.card (Port b n)=4*h b n ∧ Fintype.card (Fin (4*b)→Bool)=2^(4*b) := by
  change Fintype.card (Bool×Fin (g n))=_ ∧ _; simp [size,h,pow_two]; ring_nf; simp

theorem state (b n : ℕ) (hn : 0<n) :
    let Z := stateSum (wire b n) (weights b n hn) (h b n) b
    Z≠0 ∧ padicValNat 2 Z=2*h b n ∧ (Z:ZMod (2^creation (h b n) b))≠0 := by
  let d := weights b n hn
  obtain ⟨h0,hv⟩ := global_valuation (wire b n) (cover b n) d (h b n) b
  have hcard := (cardinalities b n).1
  refine ⟨h0,hv.trans (by rw [hcard]; unfold h; ring),?_⟩
  apply global_visible _ (cover b n)
  rw [hcard]; dsimp [creation,h]; nlinarith

theorem local_promises (b n : ℕ) (hn : 0<n) (v : V n) (x : Port b n→Bool) :
    let d := weights b n hn v
    value (h b n) d x≠0 ∧ padicValNat 2 (value (h b n) d x)=ones x ∧
    ((∑z : Port b n→Bool,value (h b n) d z:ℕ):ZMod 2)=1 ∧
    (value (h b n) d x : ZMod (2^(4*h b n+1)))=∏p,(unary (d p) (x p):ZMod (2^(4*h b n+1))) := by
  have hd := (cardinalities b n).2.2.1
  have hnz := local_nonzero _ hd.le (weights b n hn v) x
  exact ⟨hnz.1,hnz.2,local_total _ _,(canonical _ b _ _).2⟩

def starTable (b n : ℕ) (hn : 0<n) (R : Type*) [Semiring R] :
    Matrix (Fin n×Fin (4*b)→Bool) (Fin n×Fin (4*b)→Bool) R :=
  fun x y => (2^b*value (h b n) (weights b n hn (star n hn)) ((split b n).combine x y):ℕ)

theorem star_table (b n : ℕ) (hn : 0<n) (R : Type*) [Semiring R] :
    starTable b n hn R=(split b n).table R b := by
  have he : weights b n hn (star n hn)=(split b n).weights :=
    funext (fun _ => if_pos rfl)
  ext x y; simp only [starTable,he,Split.table]

theorem rank_jump (b n : ℕ) (hn : 0<n) (p : ℕ) (hp : creation (h b n) b<p) :
    Factors (starTable b n hn (ZMod (2^creation (h b n) b))) 1 ∧
    ∀k,Factors (starTable b n hn (ZMod (2^p))) k → q (h b n)≤k := by
  simp only [star_table]; exact source_jump (split b n) b p hp

theorem source_budgets (b n : ℕ) (hb : 0<b) (hn : 2≤n) (hg : 4*b≤g n) :
    rootActive (size b n) ∧ (4*h b n:ℝ)≤(size b n:ℝ)^(9/10:ℝ) ∧
      creation (h b n) b≤5*size b n := by
  have hg₀ : 4≤g n := by unfold g; omega
  have hM : size b n=(4*h b n)*g n := by unfold size h; ring
  have hh : 1≤h b n := Nat.mul_pos hb (by omega)
  have hm : 16≤size b n := by rw [hM]; nlinarith
  have hg8 : 4*b≤(g n)^8 := hg.trans (Nat.le_self_pow (by decide : 8≠0) _)
  have hdeg : 4*h b n≤(g n)^9 := by
    rw [pow_succ]; dsimp [h]; rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hg8
  refine ⟨active_of_sixteen hm,?_,?_⟩
  · have hh10 : (4*h b n)^10≤(size b n)^9 := by
      rw [hM,pow_succ (4*h b n) 9,mul_pow (4*h b n) (g n)]
      exact Nat.mul_le_mul_left _ hdeg
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using degree_real hh10
  · rw [hM]; unfold creation h
    nlinarith [Nat.mul_le_mul_left b hg₀]

#print axioms state
#print axioms local_promises
#print axioms rank_jump
#print axioms source_budgets

end Bipartite
end Paper7.Placement

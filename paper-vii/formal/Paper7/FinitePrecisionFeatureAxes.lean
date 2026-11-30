import Paper7.FinitePrecisionFeaturePadding

/-! Compilation of an actual heterogeneous shared feature DAG. The
common dimension is the largest finite axis cardinality appearing in the
records. Erasing coefficients and dimensions preserves the source topology. -/

namespace Paper7.FeaturePadding

open SharedCircuit TreeDescent FiniteArithmetic
open scoped BigOperators

variable {B R : Type}

inductive Dag (B R : Type) : {n : ℕ}→(Fin n→Axis)→Type 1 where
  | empty : Dag B R (n:=0) Fin.elim0
  | push {n : ℕ} {a : Fin n→Axis} (p : Dag B R a) (m : Axis) (g : Gate B R a m) :
      Dag B R (Fin.cases m a)

def Dag.peak : {n : ℕ}→{a : Fin n→Axis}→Dag B R a→ℕ
  | _,_,.empty => 0
  | _,_,.push p m _ => max m.size p.peak

theorem Dag.le_peak {n : ℕ} {a : Fin n→Axis} (p : Dag B R a) (j : Fin n) : (a j).size≤p.peak := by
  induction p with
  | empty => exact j.elim0
  | push p m g ih => exact Fin.cases (le_max_left _ _) (fun i=>(ih i).trans (le_max_right _ _)) j

def Gate.shape {n : ℕ} {a : Fin n→Axis} {m : Axis} : Gate B R a m→FeatureContexts.Gate B n
  | .constant _ => .constant
  | .input i _ => .input i
  | .affine i j _ _ _ => .affine i j
  | .bilinear i j _ => .bilinear i j

def Dag.shape : {n : ℕ}→{a : Fin n→Axis}→Dag B R a→Program (FeatureContexts.Gate B) n
  | _,_,.empty => .empty
  | _,_,.push p _ g => .push p.shape g.shape

variable [CommSemiring R]

def Dag.values (x : B→Bool) : {n : ℕ}→{a : Fin n→Axis}→Dag B R a→(i:Fin n)→(a i).carrier→R
  | _,_,.empty => fun i=>i.elim0
  | _,_,.push p _ g => Fin.cases (g.value x (p.values x)) (p.values x)

noncomputable def Dag.padded (D : ℕ) : {n : ℕ}→{a : Fin n→Axis}→Dag B R a→Program (FeatureProgram.Gate B R D) n
  | _,_,.empty => .empty
  | _,_,.push p _ g => .push (p.padded D) (g.padded D)

theorem Dag.padded_shape {n : ℕ} {a : Fin n→Axis} (p : Dag B R a) (D : ℕ) :
    FeatureProgram.erase (p.padded D)=p.shape := by
  induction p with
  | empty => rfl
  | push p m g ih =>
    simp only [padded,FeatureProgram.erase,shape,ih]
    cases g <;> rfl

theorem Dag.padded_values {n : ℕ} {a : Fin n→Axis} (p : Dag B R a) (D : ℕ)
    (hp : p.peak≤D) (x : B→Bool) (i : Fin n) :
    FeatureProgram.values (p.padded D) x i=pad (a i) D (p.values x i) := by
  induction p with
  | empty => exact i.elim0
  | push p m g ih =>
    have hprev : p.peak≤D := (le_max_right _ _).trans hp
    have hv := funext (fun t=>ih hprev t)
    refine Fin.cases ?_ (fun t=>ih hprev t) i
    change FeatureProgram.Gate.value x (g.padded D) (FeatureProgram.values (p.padded D) x)=_
    rw [hv]
    exact padded_gate_values D (fun t=>(p.le_peak t).trans hprev) x g (p.values x)

theorem Dag.heterogeneous_weighted [Fintype B] [DecidableEq B] {n : ℕ} {a : Fin n→Axis}
    (p : Dag B R a) (out : Fin n) (k : (a out).carrier) :
    ∃c : Circuit R (B×Bool) Unit,
      c.gates≤16*(n+1)*(Fintype.card B+1)*(p.peak+1)^3*2^(FeatureContexts.width p.shape) ∧
      evaluate (circuitMap (MvPolynomial.C : R→+*MvPolynomial (B×Bool) R) c) MvPolynomial.X ()=
        ∑x : B→Bool,(∏i,MvPolynomial.X (i,x i))*MvPolynomial.C (p.values x out k) := by
  let e := Fintype.equivFin (a out).carrier
  let j : Fin p.peak := (e k).castLE (p.le_peak out)
  let t := p.padded p.peak
  refine ⟨FeatureCompiler.weighted t out j,?_,(FeatureCompilerMap.formal_weighted t out j).trans ?_⟩
  · simpa only [t,p.padded_shape] using FeatureCompiler.weighted_cost t out j
  · apply Finset.sum_congr rfl
    intro x _
    have hv := congrFun (p.padded_values p.peak le_rfl x out) j
    have hj : j.val<(a out).size := (e k).isLt
    rw [pad_hit _ _ _ hj] at hv
    have he : (Fintype.equivFin (a out).carrier).symm ⟨j,hj⟩=k := e.symm_apply_apply k
    rw [he] at hv
    rw [show FeatureProgram.values t x out j=p.values x out k from hv]

#print axioms Dag.padded_shape
#print axioms Dag.padded_values
#print axioms Dag.heterogeneous_weighted

end Paper7.FeaturePadding

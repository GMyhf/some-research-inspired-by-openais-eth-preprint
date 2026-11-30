import Paper7.DNNFDeterminism
import Mathlib.Logic.Equiv.Fin.Basic

/-! A finite table of typed gate addresses is rendered into a genuine shared
DAG. The public address order proves each branch refers to earlier positions. -/

namespace Paper7.DNNF

variable {A V : Type} {N : ℕ}

structure GateTable (V A : Type) (N : ℕ) where
  code : A ≃ Fin N
  node : A → Gate V A
  earlier : ∀ a op f, node a=.branch op f → ∀ b, (code (f b)).val < (code a).val
  output : A

def GateTable.bodyAt (P : GateTable V A N) (a : A) : Gate V (Fin (P.code a).val) :=
  match h : P.node a with
  | .lit v b => .lit v b
  | .const b => .const b
  | .branch op f => .branch op (fun b => ⟨(P.code (f b)).val,P.earlier a op f h b⟩)

def GateTable.body (P : GateTable V A N) : (i : Fin N) → Gate V (Fin i.val) :=
  Equiv.piCongrLeft (fun i : Fin N => Gate V (Fin i.val)) P.code P.bodyAt

theorem GateTable.body_code (P : GateTable V A N) (a : A) : P.body (P.code a)=P.bodyAt a :=
  Equiv.piCongrLeft_apply_apply _ _ _ _

def GateTable.dag (P : GateTable V A N) : DAG V N := ⟨P.body,P.code P.output⟩

theorem GateTable.sem_at (P : GateTable V A N) (x : V→Bool) (a : A) :
    P.dag.sem x (P.code a) ↔ (P.node a).sem x (fun t => P.dag.sem x (P.code t)) := by
  rw [DAG.sem.eq_1 P.dag x (P.code a)]
  change (P.body _).sem _ _ ↔ _
  rw [P.body_code a]
  unfold bodyAt
  split
  next v b h => rw [h]; rfl
  next b h => rw [h]; rfl
  next op f h =>
    conv_rhs => rw [h]
    cases op <;> rfl

theorem GateTable.scope_at [DecidableEq V] (P : GateTable V A N) (a : A) :
    P.dag.scope (P.code a)=(P.node a).scope (fun t => P.dag.scope (P.code t)) := by
  rw [DAG.scope.eq_1 P.dag (P.code a)]
  change (P.body _).scope _ = _
  rw [P.body_code a]
  unfold bodyAt
  split
  next v b h => rw [h]; rfl
  next b h => rw [h]; rfl
  next op f h =>
    conv_rhs => rw [h]
    rfl

theorem GateTable.decomp [DecidableEq V] (P : GateTable V A N)
    (test : ∀ a f, P.node a=.branch true f →
      Disjoint (P.dag.scope (P.code (f false))) (P.dag.scope (P.code (f true)))) :
    P.dag.Decomp := by
  intro i
  obtain ⟨a,rfl⟩ := P.code.surjective i
  intro f hf
  change P.body _=.branch true f at hf
  rw [P.body_code a] at hf
  unfold bodyAt at hf
  split at hf
  next => cases hf
  next => cases hf
  next op children hg =>
    simp only [Gate.branch.injEq] at hf
    obtain ⟨rfl,rfl⟩ := hf
    exact test a children hg

theorem GateTable.deterministic (P : GateTable V A N)
    (test : ∀ a f, P.node a=.branch false f → ∀ q,
      ¬(P.dag.sem q (P.code (f false)) ∧ P.dag.sem q (P.code (f true)))) :
    P.dag.Deterministic := by
  intro i
  obtain ⟨a,rfl⟩ := P.code.surjective i
  intro f hf
  change P.body _=.branch false f at hf
  rw [P.body_code a] at hf
  unfold bodyAt at hf
  split at hf
  next => cases hf
  next => cases hf
  next op children hg =>
    simp only [Gate.branch.injEq] at hf
    obtain ⟨rfl,rfl⟩ := hf
    exact test a children hg

theorem prod_earlier {n m : ℕ} {i j : Fin n} (hi : i.val<j.val) (a b : Fin m) :
    (finProdFinEquiv (i,a)).val < (finProdFinEquiv (j,b)).val := by
  change a.val+m*i.val < b.val+m*j.val
  have h := Nat.mul_le_mul_left m (show i.val+1≤j.val from hi)
  rw [Nat.mul_add,Nat.mul_one] at h
  have := a.isLt
  omega

theorem prod_local {n m : ℕ} (i : Fin n) {a b : Fin m} (h : a.val<b.val) :
    (finProdFinEquiv (i,a)).val < (finProdFinEquiv (i,b)).val := by
  change a.val+m*i.val < b.val+m*i.val
  omega

end Paper7.DNNF

#print axioms Paper7.DNNF.GateTable.sem_at
#print axioms Paper7.DNNF.GateTable.decomp
#print axioms Paper7.DNNF.GateTable.deterministic

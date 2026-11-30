import Paper7.MainConditionalCost
import Paper7.MainLayoutSelection

/-! Instantiation of the deterministic chooser by the actual two-endpoint
word and single-site collision tests. Each enumerated local sample performs
one of these explicit tests. -/

namespace Paper7.MainLayout
open scoped BigOperators
open MainAverage MainConditional

variable {T A V F I:Type} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
variable [Inhabited A] [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] [Fintype I]
abbrev Keys (V F:Type) := V⊕F
abbrev Tests (I T V:Type) := (I×I)⊕(T×V×V)

def keyMap : (Keys V F→T→A)≃Scenarios T A V F where
  toFun x := (fun v => x (.inl v),fun f => x (.inr f))
  invFun p := Sum.elim p.1 p.2
  left_inv x := funext (fun j => by cases j <;> rfl)
  right_inv _ := rfl

def incidenceTest (v:I→V) (f:I→F) (s:ℚ) (i j:I) : Term (Keys V F) (T→A) where
  scope := {Sum.inl (v i),Sum.inl (v j),Sum.inr (f i),Sum.inr (f j)}
  eval q := indicator (q ⟨.inl (v i),by simp⟩=q ⟨.inl (v j),by simp⟩ ∧
      q ⟨.inr (f i),by simp⟩=q ⟨.inr (f j),by simp⟩)/s

def variableTest (s:ℚ) (t:T) (i j:V) : Term (Keys V F) (T→A) where
  scope := {Sum.inl i,Sum.inl j}
  eval q := indicator (q ⟨.inl i,by simp⟩ t=q ⟨.inl j,by simp⟩ t)/s

def tests (v:I→V) (f:I→F) (b w:ℕ) : Tests I T V→Term (Keys V F) (T→A)
  | .inl (i,j) => incidenceTest v f ((Fintype.card I:ℚ)*(b+w:ℕ)) i j
  | .inr (t,i,j) => variableTest ((Fintype.card T:ℚ)*Fintype.card V) t i j

omit [DecidableEq T] [Fintype A] [Inhabited A] [Fintype F] in
theorem tests_arity (v:I→V) (f:I→F) (b w:ℕ) (e:Tests I T V) :
    ((tests (T := T) (A := A) v f b w e).scope).card≤4 := by
  rcases e with ⟨i,j⟩|⟨t,i,j⟩
  · change (insert (Sum.inl (v i)) (insert (Sum.inl (v j)) {Sum.inr (f i),Sum.inr (f j)}):Finset (V⊕F)).card≤4
    grw [Finset.card_insert_le,Finset.card_insert_le,Finset.card_le_two]
  · exact Finset.card_le_two.trans (by decide)

noncomputable def offset (T A V I:Type) [Fintype T] [DecidableEq T] [Fintype A] [Fintype V] [Fintype I] (b w:ℕ) : ℚ :=
  ((Fintype.card I:ℚ)^2/Fintype.card (Label T A))/((Fintype.card I:ℚ)*(b+w:ℕ))+
    Fintype.card T*((Fintype.card V:ℚ)^2/Fintype.card A)/((Fintype.card T:ℚ)*Fintype.card V)

omit [Fintype F] in
theorem objective_tests (v:I→V) (f:I→F) (b w:ℕ) (x:Keys V F→T→A) :
    objective v f b w (keyMap x)=
      (∑e,(tests v f b w e).eval (fun j => x j.val))-offset T A V I b w := by
  classical
  simp only [objective,energy_formula,Fintype.sum_sum_type,Fintype.sum_prod_type,tests,
    incidenceTest,variableTest,keyMap,Equiv.coe_fn_mk,joint_eq_iff,Prod.mk.injEq,
    ← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,offset]
  ring

noncomputable def generate (v:I→V) (f:I→F) (b w:ℕ) (pool:List (T→A)) (keys:List (Keys V F)) :
    Scenarios T A V F := keyMap (produce (tests v f b w) pool (fun _ => default) keys)

theorem generate_mean (v:I→V) (f:I→F) (b w:ℕ) (pool:List (T→A)) (full:∀k,k∈pool)
    (keys:List (Keys V F)) (covered:∀j,j∈keys) :
    objective v f b w (generate v f b w pool keys)≤mean (objective (T := T) (A := A) v f b w) := by
  let all := tests (T := T) (A := A) v f b w
  let z (x:Keys V F→T→A) := ∑e,(all e).eval (fun j => x j.val)
  have better : z (produce all pool (fun _ => default) keys)≤mean z := produce_le all pool full _ keys covered
  rw [← mean_equiv (keyMap (T := T) (A := A) (V := V) (F := F)) (objective v f b w)]
  simp only [generate,objective_tests,mean_sub,mean_const]
  exact sub_le_sub_right better _

omit [Fintype F] in
theorem sample_visits (v:I→V) (f:I→F) (b w:ℕ) (pool:List (T→A)) (keys:List (Keys V F)) :
    (completeCount (tests v f b w) pool (fun _ => default) keys (fun _ => none)).2≤
      keys.length*(2*pool.length*((Fintype.card I^2+Fintype.card T*Fintype.card V^2)*
        (Fintype.card (T→A))^4)) := by
  have bound := (completeCount_bound (tests v f b w) pool (fun _ => default) keys (fun _ => none)).2
  apply bound.trans
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  simpa [Tests,Fintype.card_sum,Fintype.card_prod,pow_two] using
    visits_bound (tests (T := T) (A := A) v f b w) 4 (tests_arity v f b w)

theorem generated_balance [Nonempty T] [Nonempty I] [Nonempty V]
    (v:I→V) (f:I→F) (b w:ℕ) (positive:0<b+w)
    (hv:∀x,Fintype.card {j:I // v j=x}≤b) (hf:∀x,Fintype.card {j:I // f j=x}≤w)
    (bins:2*(b+w)*(Fintype.card (Label T A))^2≤Fintype.card I)
    (groups:2*Fintype.card T*(Fintype.card A)^2≤Fintype.card V)
    (pool:List (T→A)) (full:∀k,k∈pool) (keys:List (Keys V F)) (covered:∀j,j∈keys) :
    let p := generate v f b w pool keys
    (∀g,(∀j,f j≠g)→∀t,repair f p.2 g t=default) ∧
    (∀u,Fintype.card (Label T A)*multiplicity v f p.1 (repair f p.2) u≤2*Fintype.card I) ∧
    (∀t g,Fintype.card A*Fintype.card {x:V // p.1 x t=g}≤2*Fintype.card V) :=
  selected_bounds v f b w positive hv hf bins groups _ (generate_mean v f b w pool full keys covered)

end Paper7.MainLayout

#print axioms Paper7.MainLayout.generated_balance
#print axioms Paper7.MainLayout.sample_visits

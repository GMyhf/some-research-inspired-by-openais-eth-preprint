import Paper7.MainScalarScale

/-! The source-rate theorem for the actual arithmetic circuit on the
original free literal marks. The coefficient carrier is used only after
the circuit (including its rational constants and all source plans)
has been chosen. Its gate count includes the outer disjoint tree. -/

namespace Paper7.MainSparse
open scoped BigOperators Topology
open TreeDescent DefinitionalCNF Filter

variable {V:Type}

theorem Tree.leaves_count (tree:Tree V) : tree.leaves.length≤tree.nodes := by
  induction tree with
  | leaf F => simp [Tree.leaves,Tree.nodes]
  | branch a b ha hb => simp only [Tree.leaves,List.length_append,Tree.nodes]; omega

theorem list_cost {X:Type} (xs:List X) (f:X→ℕ) (u:ℝ) (hf:∀x∈xs,(f x:ℝ)≤u) :
    ((xs.map f).sum:ℝ)≤xs.length*u := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp hf
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,List.length_cons,Nat.cast_one]
    linarith only [a,ih b]

noncomputable def polynomialOverhead (k n:ℕ) : ℝ :=
  4*(4*k*(3*(n:ℝ))^k*n+1)*(20000*((n:ℝ)^2+1)^6+1)

noncomputable def originalGatePrice (k n:ℕ) : ℝ :=
  polynomialOverhead k n * Real.exp (20000000*(1+varConstant k:ℝ)*(n:ℝ)*
    rate k (Nat.clog 2 (Nat.clog 2 n)) (Nat.clog 2 n))

theorem compiler_price (k:ℕ) (k2:2≤k) : ∀ᶠ n:ℕ in atTop,
    ∀(V:Type) [Fintype V] [DecidableEq V],Fintype.card V=n→
    ∀plans:(G:Form V)→SourcePlan G,∀(F:CNF V), (∀c∈F,c.length≤k) →
    ((originalCircuit plans F k (parameter k (outerParameter k n))).gates:ℝ)≤originalGatePrice k n := by
  have kp : 0<k := by omega
  filter_upwards [eventual_scalar_bound,eventual_size_budget k kp,clog_atTop.eventually (eventually_rate k kp),
    clog_atTop.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1] with n good budget ratebound lp np
  intro V _ _ card plans F width
  let t := outerParameter k n
  let M := parameter k t
  let B := leafOccurrence k t
  let L := Nat.clog 2 n
  let ν := Nat.clog 2 L
  let H := varConstant k
  let T := sparsify (fromList F) k M
  let σ := (1:ℝ)/(2:ℝ)^t
  let b := (B+1:ℝ)*(ν:ℝ)^2/Real.sqrt L
  let X := 9920000*(n:ℝ)*b
  let Y := (n:ℝ)*σ
  let P0 := 20000*((n:ℝ)^2+1)^6
  let C0 := 4*(4*k*(3*(n:ℝ))^k*n+1)
  have leaf (G:Form V) (hit:G∈T.leaves) : ((plans G).circuit.gates:ℝ)≤P0*Real.exp X := by
    obtain ⟨lower,actual,square⟩ := initial_physical F k kp width t G hit n card np budget
    have h := (good V G (plans G) lower).trans (physical_price n (physical G) B lp lower square actual)
    apply h.trans_eq
    apply congrArg (P0 * ·)
    apply congrArg Real.exp
    dsimp [X,b,ν,L]; ring
  have price := list_cost T.leaves (fun G => (plans G).circuit.gates) _ leaf
  have trueG : (originalCircuit plans F k M).gates=(T.leaves.map (fun G => (plans G).circuit.gates)).sum+T.leaves.length := by
    rw [originalCircuit,addCircuit_cost,List.map_map,List.length_map]
    rfl
  have tree := (Tree.leaves_count T).trans (dyadic_tree (fromList F) k t k2 (input_width F k width))
  rw [card] at tree
  have mn : M≤n := by have h := param_le_occ k t k2; change 124*(B+1)≤n at budget; change M≤B at h; omega
  have dep := depth_polynomial k M n np mn
  have d0 : (4*(depthConstant k M*n+1):ℕ)≤4*(4*k*(3*n)^k*n+1) := by gcongr
  have pref : ((4*(depthConstant k M*n+1):ℕ):ℝ)≤C0 := by dsimp [C0]; exact_mod_cast d0
  have idx : ((n/2^t:ℕ):ℝ)≤Y := by
    have fl := Nat.div_mul_le_self n (2^t)
    dsimp only [Y,σ]
    rw [mul_one_div,le_div_iff₀ (by positivity)]
    exact_mod_cast fl
  have power : ((2^(n/2^t):ℕ):ℝ)≤Real.exp Y :=
    (by exact_mod_cast MainVisits.twoPow_exp (n/2^t) : ((2^(n/2^t):ℕ):ℝ)≤Real.exp (n/2^t:ℕ)).trans (Real.exp_le_exp.mpr idx)
  have nodes : (T.leaves.length:ℝ)≤C0*Real.exp Y := by
    apply (show (T.leaves.length:ℝ)≤((4*(depthConstant k M*n+1):ℕ):ℝ)*((2^(n/2^t):ℕ):ℝ) by exact_mod_cast tree).trans
    exact mul_le_mul pref power (by positivity) (by dsimp [C0]; positivity)
  have epos : 0≤X := by dsimp [X,b]; positivity
  have one : 1≤Real.exp X := Real.one_le_exp epos
  have add : P0*Real.exp X+1≤(P0+1)*Real.exp X := by linarith only [one]
  have all : ((originalCircuit plans F k M).gates:ℝ)≤C0*(P0+1)*Real.exp (Y+X) := by
    rw [trueG,Nat.cast_add]
    calc
      _ ≤ (T.leaves.length:ℝ)*(P0*Real.exp X)+(T.leaves.length:ℝ) := add_le_add_right price _
      _ = (T.leaves.length:ℝ)*(P0*Real.exp X+1) := by ring
      _ ≤ (C0*Real.exp Y)*((P0+1)*Real.exp X) := mul_le_mul nodes add (by dsimp [P0]; positivity)
        (by dsimp [C0]; positivity)
      _ = _ := by rw [Real.exp_add]; ring
  change σ+b≤2*(1+H:ℝ)*rate k ν L at ratebound
  have pay := mul_le_mul_of_nonneg_left ratebound (by positivity : 0≤10000000*(n:ℝ))
  have sigma : 0≤(n:ℝ)*σ := by dsimp [σ]; positivity
  have bb : 0≤(n:ℝ)*b := by dsimp [b]; positivity
  have ex : Y+X≤20000000*(1+H:ℝ)*(n:ℝ)*rate k ν L := by dsimp only [Y,X]; nlinarith only [pay,sigma,bb]
  apply all.trans
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ex) (by dsimp [C0,P0]; positivity)

theorem marked_compiler (k:ℕ) (k2:2≤k) : ∀ᶠ n:ℕ in atTop,
    ∀(V:Type) [Fintype V] [DecidableEq V],Fintype.card V=n→
      ∀(F:CNF V), (∀c∈F,c.length≤k)→∃c:Circuit ℚ (V×Bool) Unit,
        (c.gates:ℝ)≤originalGatePrice k n ∧ ∀(A:Type) [CommRing A] [Algebra ℚ A] (w:V×Bool→A),
          c.evalMap (algebraMap ℚ A) w ()=∑x:{x:V→Bool // Holds F x},∏v,w (v,x.val v) := by
  classical
  filter_upwards [eventual_plan,compiler_price k k2] with n existsPlan priced
  intro V _ _ size F width
  let plans (G:Form V) := (existsPlan V G (size ▸ physical_ge G)).some
  let M := parameter k (outerParameter k n)
  exact ⟨originalCircuit plans F k M,priced V size plans F width,fun A _ _ w => originalCircuit_correct plans F k M w⟩

end Paper7.MainSparse

#print axioms Paper7.MainSparse.compiler_price
#print axioms Paper7.MainSparse.marked_compiler

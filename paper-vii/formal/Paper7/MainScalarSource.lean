import Paper7.MainScalarNodes
import Paper7.MainVisitRate
import Paper7.CircuitFamily

/-! The actual source produces a single scalar addition/multiplication
DAG with public rational constants and one pair of free marker wires per
original variable. Cloned and verifier bits are wired to unit markers
before all Hermite nodes run. The outer circuit adds the actual
sparsification leaves, preserving the full original marking polynomial. -/

namespace Paper7.MainSparse
open scoped BigOperators Polynomial Topology
open MainScalar TreeDescent HomogeneousCompilation FiniteArithmetic MainGroups MainLayout
open DefinitionalCNF CNFCloning Filter

variable {V A:Type} [Fintype V] [DecidableEq V] [CommRing A] [Algebra ℚ A]

noncomputable def markerWire (G:Form V) (a:Clone (three G)×Bool) : Wire ℚ (V×Bool) :=
  if a.1.2=0 then a.1.1.elim (fun v => .inl (v,a.2)) (fun _ => .inr 1) else .inr 1

omit [Fintype V] [DecidableEq V] in
theorem markerWire_correct (G:Form V) (w:V×Bool→A) (a:Clone (three G)×Bool) :
    (markerWire G a).evalMap (algebraMap ℚ A) w=MainCNF.cloneWeight (three G) (gateWeights G (fun v b => w (v,b))) a.1 a.2 := by
  obtain ⟨⟨v,j⟩,b⟩ := a
  cases v <;> by_cases z:j=0 <;> simp [markerWire,MainCNF.cloneWeight,gateWeights,Wire.evalMap,z]

noncomputable def hermiteExpr (Q q:ℕ) : Expr ℚ (Fin Q×Fin (q+1)) :=
  finiteSum (fun z:Fin Q×Fin (q+1) => .binary .mul (.atom (.inr (MainHermite.weight (point Q)
    (point_inj Q) (q+1) z.1 z.2))) (.atom (.inl z)))

theorem hermiteExpr_ops (Q q:ℕ) : (hermiteExpr Q q).ops=2*Q*(q+1) := by
  simp [hermiteExpr,finiteSum_ops,Expr.ops,Fintype.card_prod]
  ring

noncomputable def SourcePlan.scalarNode {G:Form V} (A:SourcePlan G) (t:Fin (schedule (physical G)).Q) :=
  let s := schedule (physical G)
  lower s.q (nodeExpr (prepared G) (A.P.layout s.lo (s.R-1) t)
    (A.P.physicalRow (alternator s.lo (s.R-1)) (point s.Q)) (point s.Q t) s.q)

noncomputable def SourcePlan.circuit {G:Form V} (A:SourcePlan G) : Circuit ℚ (V×Bool) Unit :=
  let s := schedule (physical G)
  .seq (.wiring (markerWire G)) (.seq (CircuitFamily.bundle s.Q A.scalarNode)
    (hermiteExpr s.Q s.q).compile)

theorem SourcePlan.scalar_correct {G:Form V} (P:SourcePlan G) (w:V×Bool→A) :
    P.circuit.evalMap (algebraMap ℚ A) w ()=P.value (fun v b => w (v,b)) := by
  let s := schedule (physical G)
  let f := algebraMap ℚ A
  let z (i:Clone (three G)×Bool) := MainCNF.cloneWeight (three G) (gateWeights G (fun v b => w (v,b))) i.1 i.2
  change (hermiteExpr s.Q s.q).compile.evalMap f ((CircuitFamily.bundle s.Q P.scalarNode).evalMap f
    ((Circuit.wiring (markerWire G)).evalMap f w)) ()=_
  rw [expr_compile]
  have wf : (Circuit.wiring (markerWire G)).evalMap f w=z := funext (markerWire_correct G w)
  rw [wf,hermiteExpr,finiteSum_map,Fintype.sum_prod_type]
  simp only [Expr.evalMap,Wire.evalMap,Sum.elim_inl,Sum.elim_inr,Op.eval,CircuitFamily.bundle_correct,
    SourcePlan.value]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (_ * ·)
  exact node_scalar (prepared G) (P.P.layout s.lo (s.R-1) t) (P.P.physicalRow (alternator s.lo (s.R-1)) (point s.Q)) (point s.Q t) s.q z j

noncomputable def addCircuit : List (Circuit ℚ (V×Bool) Unit) → Circuit ℚ (V×Bool) Unit
  | [] => .wiring fun _ => .inr 0
  | a::l => .seq (.par a (addCircuit l)) (.gate .add (.inl (.inl ())) (.inl (.inr ())))

omit [Fintype V] [DecidableEq V] in
theorem addCircuit_eval (l:List (Circuit ℚ (V×Bool) Unit)) (w:V×Bool→A) :
    (addCircuit l).evalMap (algebraMap ℚ A) w ()=(l.map (fun a => a.evalMap (algebraMap ℚ A) w ())).sum := by
  induction l with
  | nil => simp [addCircuit,Circuit.evalMap,Wire.evalMap]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    change a.evalMap _ w ()+(addCircuit l).evalMap _ w ()=_+_
    rw [ih]

omit [Fintype V] [DecidableEq V] in
theorem addCircuit_cost (l:List (Circuit ℚ (V×Bool) Unit)) : (addCircuit l).gates=(l.map Circuit.gates).sum+l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [addCircuit,Circuit.gates,ih,List.map_cons,List.sum_cons,List.length_cons]; omega

noncomputable def originalCircuit (A:(G:Form V)→SourcePlan G) (F:CNF V) (k M:ℕ) : Circuit ℚ (V×Bool) Unit :=
  addCircuit ((sparsify (fromList F) k M).leaves.map (fun G => (A G).circuit))

theorem originalCircuit_correct (plans:(G:Form V)→SourcePlan G) (F:CNF V) (k M:ℕ) (w:V×Bool→A) :
    (originalCircuit plans F k M).evalMap (algebraMap ℚ A) w ()=
      ∑x:{x:V→Bool // Holds F x},∏v,w (v,x.val v) := by
  rw [originalCircuit,addCircuit_eval,List.map_map]
  change ((sparsify (fromList F) k M).leaves.map (fun G => (plans G).circuit.evalMap _ w ())).sum=_
  simp only [SourcePlan.scalar_correct,SourcePlan.correct]
  exact finite_pipeline k M F (fun v b => w (v,b))

theorem original_division_free : ∀ᶠ n:ℕ in atTop,∀(V:Type) [Fintype V] [DecidableEq V],n≤Fintype.card V→
    ∃plans:(G:Form V)→SourcePlan G,∀(F:CNF V) (k M:ℕ) (A:Type) [CommRing A] [Algebra ℚ A] (w:V×Bool→A),
      (originalCircuit plans F k M).evalMap (algebraMap ℚ A) w ()=∑x:{x:V→Bool // Holds F x},∏v,w (v,x.val v) := by
  classical
  filter_upwards [eventual_plan] with n good
  intro V _ _ large
  exact ⟨fun G => (good V G (large.trans (physical_ge G))).some,fun F k M A _ _ w => originalCircuit_correct _ F k M w⟩

end Paper7.MainSparse

#print axioms Paper7.MainSparse.SourcePlan.scalar_correct
#print axioms Paper7.MainSparse.original_division_free

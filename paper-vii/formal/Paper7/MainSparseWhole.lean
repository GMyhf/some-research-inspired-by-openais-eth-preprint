import Paper7.MainLayoutParameters
import Paper7.MainSparseScope

/-! An actual common layout per original sparsification leaf. The
quantifiers select every combinatorial packing before the coefficient
algebra and free marker values. Source rows, Hermite nodes and jet order
are fixed functions of the prepared instance; no numerical tail or
unspecified source-data assumption is left. -/

namespace Paper7.MainSparse
open scoped BigOperators Polynomial Topology
open Filter MainLayout MainGroups CNFCloning DefinitionalCNF

variable {V:Type} [Fintype V] [DecidableEq V]

noncomputable abbrev physical (G:Form V) := Fintype.card (Clone (three G))

omit [DecidableEq V] in
theorem physical_ge (G:Form V) : Fintype.card V≤physical G := by
  unfold physical
  rw [clone_card,Fintype.card_sum,Fintype.card_fin]
  omega

structure Schedule where
  L : ℕ
  ν : ℕ
  r : ℕ
  Q : ℕ
  R : ℕ
  lo : ℕ
  q : ℕ

noncomputable def schedule (N:ℕ) : Schedule :=
  let L := Nat.clog 2 N
  let ν := Nat.clog 2 L
  let r := groups L ν
  let Q := timeNodes L ν
  let R := band 1 L
  ⟨L,ν,r,Q,R,lowerEnd Q r R,3*N*(R-1)/Q⟩

def point (Q:ℕ) (i:Fin Q) : ℚ := (i.val+1:ℕ)

theorem point_inj (Q:ℕ) : Function.Injective (point Q) := by
  intro a b eq
  apply Fin.ext
  unfold point at eq
  have e : a.val+1=b.val+1 := by exact_mod_cast eq
  omega

theorem point_ne (Q:ℕ) (i:Fin Q) : point Q i≠0 := by dsimp [point]; positivity

structure SourcePlan (G:Form V) where
  h : ℕ
  P : Plan (T := Fin (schedule (physical G)).Q) G (schedule (physical G)).r h
  group_width : ∀t g,(schedule (physical G)).r*P.size t g≤2*physical G
  measure_count : ∀t,(∑g,(P.layout (schedule (physical G)).lo ((schedule (physical G)).R-1) t).count g)*
    ((schedule (physical G)).r*(schedule (physical G)).L)≤2*physical G
  enough : 3*physical G*((schedule (physical G)).R-1)<(schedule (physical G)).Q*((schedule (physical G)).q+1)

noncomputable def SourcePlan.value {R:Type} [CommRing R] [Algebra ℚ R] {G:Form V} (A:SourcePlan G)
    (w:V→Bool→R) :=
  let s := schedule (physical G)
  ∑t:Fin s.Q,∑j:Fin (s.q+1),algebraMap ℚ R (MainHermite.weight (point s.Q) (point_inj _) (s.q+1) t j)*
    MainReconstruction.readJet (s.q+1) j (MainReconstruction.node (A.P.layout s.lo (s.R-1) t) s.q
      (A.P.physicalRow (alternator s.lo (s.R-1)) (point s.Q)) (point s.Q t) (MainCNF.factors (prepared G))
      (MainCNF.cloneWeight (three G) (gateWeights G w)))

theorem SourcePlan.correct {R:Type} [CommRing R] [Algebra ℚ R] {G:Form V} (A:SourcePlan G) (w:V→Bool→R) :
    A.value w=preparedValue G w := by
  let s := schedule (physical G)
  apply Eq.symm
  apply A.P.reconstruct s.lo (s.R-1) s.q (point s.Q) (point_inj _) (point_ne _) _ _
  simpa only [Fintype.card_fin] using (Nat.mul_le_mul_right (s.R-1) (MainCNF.cloned_degree (R := R) (three G))).trans_lt A.enough

theorem eventual_plan : ∀ᶠ n:ℕ in atTop,∀(V:Type) [Fintype V] [DecidableEq V] (G:Form V),n≤physical G→Nonempty (SourcePlan G) := by
  classical
  obtain ⟨cut,beyond⟩ := eventually_atTop.1 (eventual_layout_tests 1)
  obtain ⟨cutL,largeL⟩ := eventually_atTop.1 (MainSparse.clog_atTop.eventually (eventually_ge_atTop 3))
  filter_upwards [eventually_ge_atTop (max cut cutL)] with n lower
  intro V _ _ G GN
  let N := physical G
  let s := schedule N
  have sizes := MainCNF.clone_site_bounds (three G)
  change 2*N≤Fintype.card (Site G) ∧ Fintype.card (Site G)≤3*N at sizes
  have c : cut≤N := (le_max_left ..).trans (lower.trans GN)
  have l : 3≤s.L := largeL N ((le_max_right ..).trans (lower.trans GN))
  have both := beyond N c (Fintype.card (Site G)) 3 3 (by omega) (by simpa [schedule,s] using l) (by simpa [schedule,s] using l)
  change 2≤s.r ∧ 32≤s.R ∧ 6*s.R≤s.Q ∧ s.lo+(s.R-1)≤s.Q ∧ (s.r*s.r)^s.Q≤2^(s.L/128) ∧
    2*(3+3)*((s.r*s.r)^s.Q)^2≤Fintype.card (Site G) ∧ 2*s.Q*s.r^2≤N ∧
    3*s.r^2*s.L*binomialTail s.Q s.r s.lo (s.R-1)≤(s.r*s.r)^s.Q at both
  obtain ⟨r2,r32,room,_,_,space,groupsOk,tail⟩ := both
  have qp : 0<s.Q := by omega
  have rp : 0<s.r := by omega
  letI : NeZero s.r := ⟨rp.ne'⟩
  letI : NeZero s.Q := ⟨qp.ne'⟩
  have npos : 0<N := (by positivity : 0<2*s.Q*s.r^2).trans_le groupsOk
  letI : Nonempty (Clone (three G)) := Fintype.card_pos_iff.mp npos
  letI : Nonempty (Site G) := Fintype.card_pos_iff.mp ((by omega : 0<2*N).trans_le sizes.1)
  have vars (x:Clone (three G)) : Fintype.card {j:Site G // MainCNF.coord (prepared G) j=x}≤3 :=
    (MainCNF.variable_sites _ _).le.trans (prepared_occurrences G x)
  have scopes (f:Fin (prepared G).length) : Fintype.card {j:Site G // j.1=f}≤3 :=
    (MainCNF.clause_sites _ _).le.trans (prepared_width G _ (List.getElem_mem ..))
  have label : Fintype.card (Label (Fin s.Q) (Fin s.r))=(s.r*s.r)^s.Q := by simp [Label,Fintype.card_prod]
  obtain ⟨h,P,copies,small,_⟩ := scope_packing (T := Fin s.Q) (MainCNF.coord (prepared G)) s.r 3 3
    (by decide) vars scopes (by rw [label]; exact space) (by simpa only [Fintype.card_fin] using groupsOk)
  refine ⟨h,P,small,fun t => ?_,Nat.lt_mul_div_succ _ qp⟩
  rw [P.dimension,Fintype.card_fin]
  rw [label] at copies
  let D := (s.r*s.r)^s.Q
  let bad := binomialTail s.Q s.r s.lo (s.R-1)
  change 3*s.r^2*s.L*bad≤D at tail
  have cert := (Nat.mul_le_mul_left h tail).trans (copies.trans (Nat.mul_le_mul_left 2 sizes.2))
  change s.r*(h*bad)*(s.r*s.L)≤2*N
  change h*(3*s.r^2*s.L*bad)≤2*(3*N) at cert
  nlinarith only [cert]

theorem original_marked_scan : ∀ᶠ n:ℕ in atTop,∀(V:Type) [Fintype V] [DecidableEq V],n≤Fintype.card V→
    ∃A:(G:Form V)→SourcePlan G,∀(F:CNF V) (k M:ℕ) (R:Type) [CommRing R] [Algebra ℚ R] (w:V→Bool→R),
      (((sparsify (fromList F) k M).leaves).map (fun G => (A G).value w)).sum=
        ∑x:{x:V→Bool // Holds F x},∏v,w v (x.val v) := by
  classical
  filter_upwards [eventual_plan] with n good
  intro V _ _ large
  let A (G:Form V) := (good V G (large.trans (physical_ge G))).some
  refine ⟨A,fun F k M R _ _ w => ?_⟩
  simp only [SourcePlan.correct,finite_pipeline]

end Paper7.MainSparse

#print axioms Paper7.MainSparse.eventual_plan
#print axioms Paper7.MainSparse.original_marked_scan

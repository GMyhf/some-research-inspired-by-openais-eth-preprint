import Paper7.MainLabelGenerator
import Paper7.MainLabelHeight
import Paper7.AlgebraSourceLabels

/-! Deterministic generation of the U5b bundle labels by conditional
expectations. Each local test inspects at most four vertex words. The
charged enumeration uses the same candidate search as the labels. -/
namespace Paper7.PermissionUniversalBundleLabels
open MainLayout MainAverage MainConditional
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {I V B T A:Type} [Fintype I] [Fintype V] [Fintype B] [Fintype T] [Fintype A]
  [DecidableEq V] [DecidableEq B] [DecidableEq T] [DecidableEq A] [Inhabited A]
variable (v:I→V) (b:I→B)
local notation "W" => T→A
local notation "J" => Keys V B
abbrev test (e:I×I):Term J W:=incidenceTest v b 1 e.1 e.2

omit [Fintype V] [Fintype B] in
theorem sum_test (x:J→W):energy (joint v b (keyMap x).1 (keyMap x).2)=
    (∑e,(test v b e).eval (fun j=>x j.val))-(Fintype.card I:ℚ)^2/Fintype.card (Label T A):=by
  simp only [energy_formula,Fintype.sum_prod_type,incidenceTest,keyMap,Equiv.coe_fn_mk,joint_eq_iff,Prod.mk.injEq,div_one]

noncomputable def generated (pool:List W) (keys:List J):Scenarios T A V B:=keyMap (produce (test v b) pool (fun _=>default) keys)

theorem collision (Δ:ℕ) (hl:∀j,Fintype.card {i:I //v i=j}≤Δ)
    (hr:∀u,Fintype.card {i:I //b i=u}≤Δ) (pool:List W) (full:∀w,w∈pool) (keys:List J) (covered:∀j,j∈keys):
    let z:=generated v b pool keys
    ∀r s,((SourceFilling.load (z.1∘v) (z.2∘b) r s:ℚ)-(Fintype.card I:ℚ)/Fintype.card (Label T A))^2≤2*Fintype.card I*Δ:=by
  let obj (z:Scenarios T A V B):=energy (joint v b z.1 z.2)
  let total (x:J→W):ℚ:=∑e,(test v b e).eval (fun j=>x j.val)
  have cheap:total (produce (test v b) pool (fun _=>default) keys)≤mean total:=produce_le _ _ full _ _ covered
  have avg:obj (generated v b pool keys)≤mean obj:=by
    rw [←mean_equiv (keyMap (T:=T) (A:=A) (V:=V) (F:=B)) obj]
    simp only [obj,generated,sum_test,mean_sub,mean_const]
    exact sub_le_sub_right cheap _
  dsimp only;intro r s;rw [←SourceLabels.class_mass]
  apply (energy_term _ _).trans
  apply avg.trans
  exact (incidence_energy v b Δ Δ hl hr).trans_eq (by push_cast;ring)

omit [Fintype V] [Fintype B] in
theorem visits (pool:List W) (keys:List J):
    (completeCount (test v b) pool (fun _=>default) keys (fun _=>none)).2≤
      keys.length*(2*pool.length*(Fintype.card I^2*(Fintype.card W)^4)):=by
  apply (completeCount_bound (test v b) pool (fun _=>default) keys (fun _=>none)).2.trans
  apply Nat.mul_le_mul_left;apply Nat.mul_le_mul_left
  rw [pow_two (Fintype.card I),←Fintype.card_prod]
  apply visits_bound _ 4
  rintro ⟨i,j⟩
  change (insert (Sum.inl (v i)) (insert (Sum.inl (v j)) {Sum.inr (b i),Sum.inr (b j)}):Finset J).card≤4
  grw [Finset.card_insert_le,Finset.card_insert_le,Finset.card_le_two]

#print axioms sum_test
#print axioms collision
#print axioms visits
end Paper7.PermissionUniversalBundleLabels

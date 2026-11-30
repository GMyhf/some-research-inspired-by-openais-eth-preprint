import Paper7.QuantumFiniteAbsorption
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas

/-! The fair-coin equations arise from actual finite stopping-time
distributions. Their increasing exact finite-horizon values converge
to the absorption probability, including paths of unbounded length. -/
namespace Paper7.QuantumCoin
open QuantumFiniteAbsorption Filter Topology
noncomputable def law (m:Table S) (hit:Bool→Bool):ℕ→Bool⊕S→ℝ
  | 0,q=>q.elim (fun b=>if hit b then 1 else 0) (fun _=>0)
  | t+1,q=>(law m hit t (advance m q false)+law m hit t (advance m q true))/2
theorem terminal (m:Table S) (hit:Bool→Bool) (b:Bool) (t:ℕ):law m hit t (.inl b)=if hit b then 1 else 0:=by
  induction t with | zero=>rfl | succ t ih=>change (law m hit t (.inl b)+law m hit t (.inl b))/2=_;rw [ih];ring
theorem range_ (m:Table S) (hit:Bool→Bool) (q:Bool⊕S) (t:ℕ):0≤law m hit t q ∧ law m hit t q≤1:=by
  induction t generalizing q with
  | zero=>cases q with | inl b=>cases h:hit b <;>simp [law,h] | inr s=>norm_num [law]
  | succ t ih=>rw [law];obtain ⟨a,b⟩:=ih (advance m q false);obtain ⟨c,d⟩:=ih (advance m q true);constructor <;>linarith
theorem growing (m:Table S) (hit:Bool→Bool) (q:Bool⊕S):Monotone (fun t=>law m hit t q):=by
  apply monotone_nat_of_le_succ;intro t
  induction t generalizing q with
  | zero=>cases q with | inl b=>rw [terminal,terminal] | inr s=>exact (range_ m hit _ 1).1
  | succ t ih=>change (_+_)/2≤(_+_)/2;exact div_le_div_of_nonneg_right (add_le_add (ih (advance m q false)) (ih (advance m q true))) (by norm_num)
noncomputable def prob (m:Table S) (hit:Bool→Bool) (q:Bool⊕S):ℝ:=⨆t,law m hit t q
theorem converges (m:Table S) (hit:Bool→Bool) (q:Bool⊕S):Tendsto (fun t=>law m hit t q) atTop (𝓝 (prob m hit q)):=
  tendsto_atTop_ciSup (growing m hit q) ⟨1,fun _ ⟨t,eq⟩=>eq ▸ (range_ m hit q t).2⟩
theorem stop (m:Table S) (hit:Bool→Bool) (b:Bool):prob m hit (.inl b)=if hit b then 1 else 0:=by
  simp [prob,terminal]
theorem split_ (m:Table S) (hit:Bool→Bool) (q:Bool⊕S):
    prob m hit q=(prob m hit (advance m q false)+prob m hit (advance m q true))/2:=by
  have t1:=(converges m hit q).comp (tendsto_add_atTop_nat 1)
  have t2:=((converges m hit (advance m q false)).add (converges m hit (advance m q true))).div_const 2
  exact tendsto_nhds_unique t1 t2
theorem first_ (m:Table S) (s:S):let p:=fun s=>prob m id (.inr s)
    2*p s=read p (m s false)+read p (m s true)+(bias m s:ℝ):=by
  let p:=fun s=>prob m id (.inr s)
  have each (q:Bool⊕S):prob m id q=read p q+(bill q:ℝ):=by
    cases q with
    | inl b=>rw [stop];cases b <;>simp [QuantumFiniteAbsorption.read,bill]
    | inr s=>simp [QuantumFiniteAbsorption.read,bill,p]
  have eq:=split_ m id (.inr s)
  change p s=(prob m id (m s false)+prob m id (m s true))/2 at eq
  rw [each,each] at eq;change 2*p s=_;unfold bias;push_cast;linarith
theorem rational [Fintype S] (m:Table S) (live:Live m):∃v:S→ℚ,∀s,prob m id (.inr s)=(v s:ℝ):=
  QuantumFiniteAbsorption.rational m live _ (first_ m)
#print axioms rational
end Paper7.QuantumCoin

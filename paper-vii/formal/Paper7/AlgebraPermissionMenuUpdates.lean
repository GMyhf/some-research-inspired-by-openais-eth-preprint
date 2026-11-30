import Paper7.AlgebraPermissionBranchProducts
import Paper7.AlgebraPermissionUpdatePrice

/-! Full-input data-dependent numerical updates on the same growing-menu
cube. Only the numerical behaviour on that cube enters the price. -/
namespace Paper7.PermissionMenuUpdates

open Finset CopyCuts PermissionJointPrice PermissionProtocolLeaves PermissionUpdateTrace
  PermissionSubcubeFactors PermissionBundleFrame PermissionProbeTranscript PermissionAdaptiveWitness
  PermissionBranchProducts
open scoped BigOperators Classical

variable {N K:ℕ} {Q O:Type} [Fintype Q] [DecidableEq Q] {C:Q→Port N K→Bool}
  {q:Q} (a:Local C q)

noncomputable def piece : Piece C Unit ℚ where
  branch:=()
  cut:=q
  rank:=1
  selector _:=⟨1,fun _=>1,fun _=>1⟩
  width:=(PermissionUpdateTrace.scalar a).count
  locals i:=⟨1,(PermissionUpdateTrace.scalar a).left i,(PermissionUpdateTrace.scalar a).right i⟩
  value x:=eval a.tree a.lhs a.rhs (fun p=>x p.val) (fun p=>x p.val)

omit [Fintype Q] [DecidableEq Q] in
theorem factors (x:Port N K→Bool) : (∑j,((piece a).locals j).value x)=(piece a).value x := by
  apply Eq.trans _ (evaluates a x)
  simp only [piece,Factor.value,PermissionMixedBlocks.Item.raw,item,PermissionMixedBlocks.Item.terms,
    PermissionMixedBlocks.Item.Index,work,PermissionUpdateTrace.scalar,one_mul]

variable (run:(Port N K→Bool)→List (Q×ℚ)) (tasks:(i:Fin (longest run))→(q:Q)→Local C q)
  (m:Q→ℕ)

noncomputable def parts (i:Fin (longest run)×Q) := piece (tasks i.1 i.2)

omit [DecidableEq Q] in
theorem charged : PermissionBranchProducts.total (parts run tasks) m≤PermissionUpdatePrice.total run tasks m := by
  apply sum_le_sum
  intro i _
  change (↑(1*(PermissionUpdateTrace.scalar (tasks i.1 i.2)).count):ℚ)*(1/(2:ℚ)^m i.2) ≤ _
  rw [one_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast cost (tasks i.1 i.2)

variable {P:Program (Edge N) K O} {hist:Frame (Edge N) K×O} {root:Fin N}
  (w:Choice P hist root C m)

theorem original (out:(Port N K→Bool)→ℤ)
    (actual:∀b i q,let x:=w.cube.inputs b;eval (tasks i q).tree (tasks i q).lhs (tasks i q).rhs
      (fun p=>x p.val) (fun p=>x p.val)=position (run x) i.val q)
    (recovery:∀b,let x:=w.cube.inputs b;∃e:ℤ,((run x).map Prod.snd).sum=(out x:ℚ)+2*e) :
    ((∀b,(out (w.cube.inputs b):ZMod 2)=(countCNF root (w.cube.inputs b):ZMod 2)) →
      1≤PermissionUpdatePrice.total run tasks m) ∧
    ((∀b,countCNF root (w.cube.inputs b)≤1 → (out (w.cube.inputs b):ZMod 2)=(countCNF root (w.cube.inputs b):ZMod 2)) →
      (w.kept.card.choose (w.kept.card/2):ℚ)/2^w.kept.card≤PermissionUpdatePrice.total run tasks m) := by
  let A:=parts run tasks
  have h:=PermissionBranchProducts.integral m (fun _=>()) w A (by intro b i;simp [A,parts,piece,Factor.value])
    (fun b i _=>factors _ _) out (by
      intro b
      let x:=w.cube.inputs b
      obtain ⟨e,eq⟩:=recovery b
      refine ⟨e,?_⟩
      unfold chosen
      simp only [A,parts,piece,ite_true,Fintype.sum_prod_type,actual]
      exact (sum_positions (run x) _ (bound run x)).trans eq)
  exact ⟨fun h' =>(h.1 h').trans (charged run tasks m),fun h'=>(h.2 h').trans (charged run tasks m)⟩

theorem middle (k:ℕ) : 1/((k:ℚ)+1)≤(k.choose (k/2):ℚ)/2^k := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [one_mul,mul_comm] using (show (2:ℚ)^k≤(k+1)*(k.choose (k/2):ℚ) by exact_mod_cast DecisionMinor.middle k)

#print axioms factors
#print axioms charged
#print axioms original
#print axioms middle
end Paper7.PermissionMenuUpdates

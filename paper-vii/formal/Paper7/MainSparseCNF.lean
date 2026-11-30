import Paper7.MainSparseParameter
import Paper7.MainCNFCloned
import Paper7.WeightedCNF

/-! An actual end-to-end finite source bridge: disjoint weighted
sparsification, deterministic OR/NAND verifier, width-three unique extension,
occurrence-three copying, literal weight ownership and independent degree. -/

namespace Paper7.MainSparse
open scoped BigOperators
open DefinitionalCNF SharedCircuit BooleanExpressions CNFCloning MainGroups

variable {V R:Type} [Fintype V] [DecidableEq V]

noncomputable def write (F:Form V) : CNF V := F.toList.map Finset.toList

omit [Fintype V] in
theorem read_write (F:Form V) : fromList (write F)=F := by
  ext C
  simp [fromList,write]

omit [Fintype V] in
theorem write_models (F:Form V) (x:V→Bool) : models F x ↔ Holds (write F) x := by
  have eq := model_bridge (write F) x
  rwa [normalize_models,read_write] at eq

omit [Fintype V] [DecidableEq V] in
theorem write_length (F:Form V) : ((write F).map List.length).sum = ∑C∈F,C.card := by
  simp [write,List.map_map,Function.comp_def,Finset.sum_map_toList]

omit [Fintype V] in
theorem clauses_bound (F:Form V) : F.card≤(∑C∈F,C.card)+1 := by
  have one (C:Cl V) (hc:C∈F.erase ∅) : 1≤C.card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hc))
  have a := Finset.sum_le_sum (s := F.erase ∅) (fun C h => one C h)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at a
  have b := Finset.sum_le_sum_of_subset (f := fun C:Cl V => C.card) (Finset.erase_subset ∅ F)
  change (∑C∈F.erase ∅,C.card)≤(∑C∈F,C.card) at b
  by_cases empty:(∅:Cl V)∈F
  · rw [Finset.card_erase_of_mem empty] at a
    omega
  · rw [Finset.erase_eq_of_notMem empty] at a
    omega

theorem literal_sum (F:Form V) : (∑C∈F,C.card)=∑v, (occurrence F (v,false)+occurrence F (v,true)) := by
  calc
    _ = ∑C∈F,∑l:Lit V,if l∈C then 1 else 0 := by simp
    _ = ∑l:Lit V, occurrence F l := by
      rw [Finset.sum_comm]
      simp [occurrence]
    _ = _ := by rw [Fintype.sum_prod_type]; simp [add_comm]

omit [Fintype V] in
theorem input_width (F:CNF V) (k:ℕ) (w:∀C∈F,C.length≤k) : widthAtMost (fromList F) k := by
  intro C member
  obtain ⟨D,hD,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
  exact D.toFinset_card_le.trans (w D hD)

noncomputable def verifier (F:Form V) : Built V 0 := BooleanExpressions.build (WeightedCNF.sourceExpr (write F)) .empty

noncomputable def three (F:Form V) : CNF (V⊕Fin (verifier F).length) :=
  withOutput (verifier F).body (verifier F).output

noncomputable def gateWeights [One R] (F:Form V) (w:V→Bool→R) : V⊕Fin (verifier F).length→Bool→R :=
  Sum.elim w (fun _ _ => 1)

omit [Fintype V] in
theorem verifier_bits (F:Form V) (x:V→Bool) :
    (verifier F).body.run (BoolGate.interpret x) (verifier F).output = true ↔ models F x := by
  unfold verifier
  rw [(build_correct (WeightedCNF.sourceExpr (write F)) .empty x).2,WeightedCNF.sourceExpr_eval]
  exact (write_models F x).symm

omit [Fintype V] in
theorem verifier_size (F:Form V) : (verifier F).length≤8*(∑C∈F,C.card)+4 := by
  have b := WeightedCNF.sourceExpr_charge (write F)
  rw [write_length] at b
  change (BooleanExpressions.build (WeightedCNF.sourceExpr (write F)) .empty).length≤_
  rw [BooleanExpressions.build_length,Nat.zero_add]
  have len : (write F).length=F.card := by simp [write]
  rw [len] at b
  have f := clauses_bound F
  omega

omit [Fintype V] [DecidableEq V] in
theorem three_width (F:Form V) : ∀c∈three F,c.length≤3 :=
  (output_size (verifier F).body (verifier F).output).2

theorem leaf_size (F:Form V) (B:ℕ) (small:∀v,occurrence F (v,false)+occurrence F (v,true)≤B) :
    Fintype.card (Clone (three F))≤(80*B+1)*Fintype.card V+43 := by
  have lengths (Cs:CNF (V⊕Fin (verifier F).length)) (cap:∀c∈Cs,c.length≤3) :
      (Cs.map List.length).sum≤3*Cs.length := by
    induction Cs with
    | nil => simp
    | cons c Cs ih =>
      have h := ih (fun x hx => cap x (List.mem_cons_of_mem _ hx))
      have own := cap c List.mem_cons_self
      simp only [List.map_cons,List.sum_cons,List.length_cons]; omega
  have l := lengths _ (three_width F)
  have terms := (output_size (verifier F).body (verifier F).output).1
  change (three F).length≤3*(verifier F).length+1 at terms
  have cost := verifier_size F
  have lit := Finset.sum_le_sum (s := Finset.univ) (fun v _ => small v)
  rw [←literal_sum] at lit
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at lit
  rw [clone_card,Fintype.card_sum,Fintype.card_fin]
  nlinarith

omit [DecidableEq V] in
theorem prepared_width (F:Form V) : ∀c∈CNFCloning.encode (three F),c.length≤3 :=
  CNFCloning.encode_width _ (three_width F)

theorem prepared_occurrences (F:Form V) (v:Clone (three F)) :
    occurrences (CNFCloning.encode (three F)) v≤3 := occurrence_three _ _

noncomputable def preparedValue [CommRing R] (F:Form V) (w:V→Bool→R) : R :=
  ∑A,mark (MainCNF.cloneWeight (three F) (gateWeights F w)) A*
    MvPolynomial.eval (fun i => MainDifferences.point A (MainCNF.coord (CNFCloning.encode (three F)) i))
      (whole (MainCNF.factors (CNFCloning.encode (three F))))

theorem prepared_weight [CommRing R] (F:Form V) (w:V→Bool→R) :
    preparedValue F w=weight F (fun x => ∏v,w v (x v)) := by
  classical
  rw [preparedValue,MainCNF.cloned_value]
  let e := (DefinitionalCNF.solutionEquiv (verifier F).body (verifier F).output).trans
    (Equiv.subtypeEquivRight (verifier_bits F))
  let z (x:{x:V→Bool // models F x}) := ∏v,w v (x.val v)
  calc
    _ = ∑x:{x:_ // Holds (three F) x}, z (e x) := by
      apply Finset.sum_congr rfl
      intro x _
      simp [z,e,DefinitionalCNF.solutionEquiv,gateWeights,Fintype.prod_sum_type]
    _ = ∑x,z x := e.sum_comp z
    _ = _ := by
      unfold weight
      rw [←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]

theorem finite_pipeline [CommRing R] (k M:ℕ) (F:CNF V) (w:V→Bool→R) :
    (((sparsify (fromList F) k M).leaves).map (fun G => preparedValue G w)).sum=
      ∑x:{x:V→Bool // Holds F x},∏v,w v (x.val v) := by
  classical
  simp only [prepared_weight,sparsify_value]
  unfold weight
  have eq (x:V→Bool) : models (fromList F) x ↔ Holds F x := (normalize_models _ _).symm.trans (model_bridge F x)
  simp_rw [propext (eq _)]
  rw [←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]

end Paper7.MainSparse

#print axioms Paper7.MainSparse.leaf_size
#print axioms Paper7.MainSparse.finite_pipeline

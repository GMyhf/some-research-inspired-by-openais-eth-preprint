import Paper7.MainSuppliedCoordinates
import Paper7.MainReconstruction

/-! The N2 acquisition, shared jet arithmetic and arbitrary scalar readout
for the supplied implementation. The final carrier includes formal inputs. -/
namespace Paper7.MainSupplied

open TreeDescent HomogeneousCompilation MainScalar MainReconstruction Polynomial
open scoped BigOperators Polynomial

variable {I H O Y A : Type} [CommRing A]

def pair (d : ℕ) (op : Op) : Circuit ℚ (Fin (d+1) ⊕ Fin (d+1)) (Fin (d+1)) :=
  .bundle (fun j => (pairExpr d op j).compile)

theorem pair_bound (d : ℕ) (op : Op) : (pair d op).gates ≤ 2*(d+1)^2 := by
  change (∑ j, (pairExpr d op j).compile.gates)≤_
  calc
    _ ≤ ∑ _ : Fin (d+1), 2*(d+1) := Finset.sum_le_sum (fun j _ => (Expr.compile_ops _).le.trans (pair_cost _ _ j))
    _ = _ := by simp;ring

theorem pair_correct (φ : ℚ→+*A) (d : ℕ) (op : Op) (x y : Jet A (d+1)) (j : Fin (d+1)) :
    (pair d op).evalMap φ (Sum.elim (fun k => readJet _ k x) (fun k => readJet _ k y)) j =
    readJet _ j (op.eval x y) := by
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective y
  change ((pairExpr d op j).compile).evalMap φ
    (Sum.elim (fun k => readJet _ k (takeJet _ f)) (fun k => readJet _ k (takeJet _ g))) ()=_
  simp only [read_take,expr_compile]
  rw [pair_eval]
  cases op <;> simp only [Op.eval,←map_add,←map_mul] <;> exact (read_take ..).symm

noncomputable def jets (d : ℕ) (P : Circuit ℚ[X] H O) : Circuit ℚ (H×Fin (d+1)) (O×Fin (d+1)) :=
  translate (fun c j => c.coeff j.val) (pair d) P

theorem jets_correct (φ : ℚ→+*A) (d : ℕ) (P : Circuit ℚ[X] H O) (x : H→Jet A (d+1)) (o : O)
    (j : Fin (d+1)) :
    (jets d P).evalMap φ (fun t => readJet _ t.2 (x t.1)) (o,j) =
      readJet _ j (P.evalMap ((takeJet _).comp (mapRingHom φ)) x o) := by
  exact translate_correct _ _ (fun z t => readJet _ t z) _ _ (fun c t => by
    change _=readJet _ t (takeJet _ (c.map φ))
    rw [read_take,coeff_map]) (pair_correct φ d) P x o j

noncomputable def jetOf (d : ℕ) (v : Fin (d+1)→A) : Jet A (d+1) :=
  takeJet _ (∑ i, monomial i.val (v i))

theorem read_jetOf (d : ℕ) (v : Fin (d+1)→A) (j : Fin (d+1)) : readJet _ j (jetOf d v)=v j := by
  classical
  rw [jetOf,read_take,finset_sum_coeff]
  simp only [coeff_monomial,Fin.val_inj]
  simp

noncomputable def implementation (d : ℕ) (get : Circuit ℚ I (H×Fin (d+1))) (P : Circuit ℚ[X] H O)
    (output : Circuit ℚ (O×Fin (d+1)) Y) := Circuit.seq (Circuit.seq get (jets d P)) output

theorem implementation_gates (d : ℕ) (get : Circuit ℚ I (H×Fin (d+1))) (P : Circuit ℚ[X] H O)
    (output : Circuit ℚ (O×Fin (d+1)) Y) :
    (implementation d get P output).gates ≤ get.gates+output.gates+2*(d+1)^2*P.gates := by
  have bound := charge_bound (fun op => (pair d op).gates) _ (pair_bound d) P
  simp only [implementation,Circuit.gates,jets,translate_charge]
  omega

theorem implementation_value (φ : ℚ→+*A) (d : ℕ) (get : Circuit ℚ I (H×Fin (d+1))) (P : Circuit ℚ[X] H O)
    (output : Circuit ℚ (O×Fin (d+1)) Y) (x : I→A) :
    (implementation d get P output).evalMap φ x =
      output.evalMap φ (fun t => readJet _ t.2 (P.evalMap ((takeJet _).comp (mapRingHom φ))
        (fun i => jetOf d (fun j => get.evalMap φ x (i,j))) t.1)) := by
  apply congrArg (output.evalMap φ)
  funext t
  let a (i : H) := jetOf d (fun j => get.evalMap φ x (i,j))
  have e : (fun q : H×Fin (d+1) => readJet _ q.2 (a q.1))=get.evalMap φ x :=
    funext fun q => read_jetOf .. 
  have h := jets_correct φ d P a t.1 t.2
  rw [e] at h
  exact h

/-- A lower bound for the same formal scalar model applies to the assembled
circuit. The predicate can include the layout and all legal formal restrictions. -/
theorem imported_price (d : ℕ) (get : Circuit ℚ I (H×Fin (d+1))) (P : Circuit ℚ[X] H O)
    (output : Circuit ℚ (O×Fin (d+1)) Y) (target : Y→MvPolynomial I ℚ) (price : ℕ)
    (lower : ∀ c : Circuit ℚ I Y, c.evalMap MvPolynomial.C MvPolynomial.X=target → price≤c.gates)
    (computes : output.evalMap MvPolynomial.C (fun t => readJet _ t.2
      (P.evalMap ((takeJet _).comp (mapRingHom MvPolynomial.C))
        (fun i => jetOf d (fun j => get.evalMap MvPolynomial.C MvPolynomial.X (i,j))) t.1))=target) :
    price ≤ get.gates+output.gates+2*(d+1)^2*P.gates := by
  apply (lower (implementation d get P output) ((implementation_value ..).trans computes)).trans
  exact implementation_gates .. 

end Paper7.MainSupplied

#print axioms Paper7.MainSupplied.implementation_gates
#print axioms Paper7.MainSupplied.implementation_value
#print axioms Paper7.MainSupplied.imported_price

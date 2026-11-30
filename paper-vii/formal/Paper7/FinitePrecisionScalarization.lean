import Paper7.FinitePrecisionCoordinates

/-! Shared, gate-by-gate scalar restriction. A vector-valued subcircuit is
evaluated once per original branch; its output coordinates are wiring.
All structure constants at a multiplication gate are scalar literals. -/

namespace Paper7.RadixGrid

open HomogeneousCompilation TreeDescent MvPolynomial
open scoped BigOperators

variable {I V : Type} {F E : Type*} [Field F] [Field E] [Algebra F E] {e : ℕ}
variable (b : Module.Basis (Fin e) F E)

noncomputable def coordinateWire (w : Wire E I) (t : Fin e) : Wire F (I×Fin e) := match w with
  | .inl i => .inl (i,t)
  | .inr c => .inr (b.repr c t)

noncomputable def coordinateExpr (op : Op) (a z : Wire E I) (t : Fin e) : Expr F (I×Fin e) :=
  match op with
  | .add => .binary .add (.atom (coordinateWire b a t)) (.atom (coordinateWire b z t))
  | .mul => sumExpr e (fun i=>sumExpr e (fun j=> .binary .mul
      (.binary .mul (.atom (coordinateWire b a i)) (.atom (coordinateWire b z j)))
      (.atom (.inr (b.repr (b i*b j) t)))))

noncomputable def coordinateGate (op : Op) (a z : Wire E I) : Circuit F (I×Fin e) (Unit×Fin e) :=
  .seq (.bundle (fun t=>(coordinateExpr b op a z t).compile)) (.wiring fun z=>.inl z.2)

theorem coordinateGate_cost (he : 0<e) (op : Op) (a z : Wire E I) :
    (coordinateGate b op a z).gates≤4*e^3 := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  cases op <;> simp [coordinateGate,Circuit.gates,coordinateExpr,Expr.ops,sumExpr_ops] <;>
    ring_nf <;> omega

theorem coordinateWire_reconstruct (x : I×Fin e→MvPolynomial V F) (w : Wire E I) :
    reconstruct b (fun t=>Wire.evalMap C x (coordinateWire b w t))=
      Wire.evalMap C (fun i=>reconstruct b (fun t=>x (i,t))) w := by
  cases w with
  | inl i => rfl
  | inr c => exact reconstruct_constants b c

theorem coordinateGate_reconstruct (x : I×Fin e→MvPolynomial V F) (op : Op) (a z : Wire E I) :
    reconstruct b (fun t=>(coordinateGate b op a z).evalMap C x ((),t))=
      op.eval (Wire.evalMap C (fun i=>reconstruct b (fun t=>x (i,t))) a)
        (Wire.evalMap C (fun i=>reconstruct b (fun t=>x (i,t))) z) := by
  change reconstruct b (fun t=>(coordinateExpr b op a z t).compile.evalMap C x ())=_
  simp_rw [expr_compile]
  cases op with
  | add => simp only [coordinateExpr,Expr.evalMap,Op.eval,reconstruct_add,coordinateWire_reconstruct]
  | mul =>
    simp only [coordinateExpr,sumExpr_evalMap,Expr.evalMap,Op.eval]
    exact (reconstruct_mul b _ _).trans
      (congrArg₂ (·*·) (coordinateWire_reconstruct b x a) (coordinateWire_reconstruct b x z))

/-- Parallel scalar subcircuits have vector-valued outputs after
restriction of scalars. Each branch is retained once in this bundle. -/
def gather {J : Type} {R : Type*} : (n : ℕ)→
    (Fin n→Circuit R J (Unit×Fin e))→Circuit R J (Fin n×Fin e)
  | 0,_ => .wiring fun z=>z.1.elim0
  | n+1,qs => .seq (.par (qs 0) (gather n (fun i=>qs i.succ)))
      (.wiring fun z=>Fin.cases (.inl (.inl ((),z.2))) (fun i=>.inl (.inr (i,z.2))) z.1)

theorem gather_cost {R : Type*} {J : Type} (n : ℕ) (qs : Fin n→Circuit R J (Unit×Fin e)) :
    (gather n qs).gates=∑ i,(qs i).gates := by
  induction n with
  | zero => simp [gather,Circuit.gates]
  | succ n ih => simp [gather,Circuit.gates,ih,Fin.sum_univ_succ]

theorem gather_values {R S : Type*} [CommRing R] [CommRing S] {J : Type} (f : R→+*S) (n : ℕ)
    (qs : Fin n→Circuit R J (Unit×Fin e)) (x : J→S) (i : Fin n) (t : Fin e) :
    (gather n qs).evalMap f x (i,t)=(qs i).evalMap f x ((),t) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih => exact Fin.cases rfl (fun j=>ih (fun k=>qs k.succ) j) i

noncomputable def scalarize : {J O : Type}→Circuit E J O→Circuit F (J×Fin e) (O×Fin e)
  | _,_,.wiring w => .wiring fun z=>coordinateWire b (w z.1) z.2
  | _,_,.gate op a z => coordinateGate b op a z
  | _,_,.seq p q => .seq (scalarize p) (scalarize q)
  | _,_,.par p q => .seq (.par (scalarize p) (scalarize q))
      (.wiring fun z=>match z.1 with
        | .inl i=>.inl (.inl (i,z.2)) | .inr i=>.inl (.inr (i,z.2)))
  | _,_,.bundle qs => gather _ (fun i=>scalarize (qs i))

theorem scalarize_cost (he : 0<e) {J O : Type} (P : Circuit E J O) :
    (scalarize b P).gates≤4*e^3*P.gates := by
  induction P with
  | wiring w => simp [scalarize,Circuit.gates]
  | gate op a z => simpa only [scalarize,Circuit.gates,mul_one] using coordinateGate_cost b he op a z
  | seq p q hp hq => simpa only [scalarize,Circuit.gates,mul_add] using Nat.add_le_add hp hq
  | par p q hp hq => simpa only [scalarize,Circuit.gates,add_zero,mul_add] using Nat.add_le_add hp hq
  | bundle qs ih =>
    simp only [scalarize,gather_cost,Circuit.gates,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _=>ih i)

theorem scalarize_reconstruct {J O : Type} (P : Circuit E J O) (x : J×Fin e→MvPolynomial V F) (o : O) :
    reconstruct b (fun t=>(scalarize b P).evalMap C x (o,t))=
      P.evalMap C (fun i=>reconstruct b (fun t=>x (i,t))) o := by
  induction P with
  | wiring w => exact coordinateWire_reconstruct b x (w o)
  | gate op a z => exact coordinateGate_reconstruct b x op a z
  | seq p q hp hq =>
    change reconstruct b (fun t=>(scalarize b q).evalMap C ((scalarize b p).evalMap C x) (o,t))=_
    rw [hq]
    simp_rw [hp]
    rfl
  | par p q hp hq => cases o with
    | inl i => exact hp x i
    | inr i => exact hq x i
  | bundle qs ih => simp only [scalarize,gather_values];exact ih o x ()

noncomputable def descend (j : Fin e) (P : Circuit E I Unit) : Circuit F I Unit :=
  .seq (.wiring fun z=>if z.2=j then .inl z.1 else .inr 0)
    (.seq (scalarize b P) (.wiring fun _=>.inl ((),j)))

theorem descend_component (he : 0<e) (j : Fin e) (hj : b j=1) (P : Circuit E I Unit)
    (d : ℕ) (H : MvPolynomial I F)
    (h : homogeneousComponent d (P.evalMap C X ())=MvPolynomial.map (algebraMap F E) H) :
    (descend b j P).gates≤4*e^3*P.gates ∧
      homogeneousComponent d ((descend b j P).evalMap C X ())=H := by
  constructor
  · simpa only [descend,Circuit.gates,add_zero,zero_add] using scalarize_cost b he P
  · let init : Circuit F I (I×Fin e) := .wiring fun z=>if z.2=j then .inl z.1 else .inr 0
    change homogeneousComponent d ((scalarize b P).evalMap C (init.evalMap C X) ((),j))=H
    apply component_coordinate b j hj (fun t=>(scalarize b P).evalMap C (init.evalMap C X) ((),t)) d H
    rw [scalarize_reconstruct]
    have hin : (fun i=> reconstruct b (fun t=>init.evalMap C X (i,t)))=(X : I→MvPolynomial I E) := by
      funext i
      have hh : (fun t=>init.evalMap C X (i,t))=(fun t=>if t=j then X i else 0) := by
        funext t; by_cases ht : t=j <;> simp [init,Circuit.evalMap,Wire.evalMap,ht]
      rw [hh,reconstruct_raw b j hj,map_X]
    rwa [hin]

#print axioms scalarize_cost
#print axioms scalarize_reconstruct
#print axioms descend_component

end Paper7.RadixGrid

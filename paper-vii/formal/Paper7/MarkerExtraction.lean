import Paper7.PolynomialCircuit
import Paper7.ReesCircuit

namespace Paper7.MarkerExtraction

open TreeDescent HomogeneousCompilation MvPolynomial

variable {I J R S : Type} [CommRing R] [CommRing S]

def inputs (d : ℕ) : Circuit R J ((I⊕J)×Fin (d+1)) :=
  .wiring (fun z => z.1.elim
    (fun _ => .inr (if z.2.val=1 then 1 else 0))
    (fun j => if z.2.val=0 then .inl j else .inr 0))

def extract (c : Circuit R (I⊕J) Unit) (d : ℕ) : Circuit R J Unit :=
  .seq (inputs d) (.seq (PolynomialCircuit.compile d c)
    (.wiring (fun _ => .inl ((),Fin.last d))))

theorem cost (c : Circuit R (I⊕J) Unit) (d : ℕ) :
    (extract c d).gates≤2*(d+1)^2*c.gates := by
  simpa only [extract,inputs,Circuit.gates,zero_add,add_zero] using PolynomialCircuit.cost d c

theorem input_value (f : R →+* S) (d : ℕ) (x : J → S) :
    (inputs (I:=I) d).evalMap f x=
      (fun z : (I⊕J)×Fin (d+1) =>
        ((Sum.elim (fun _ : I => Polynomial.X) (fun j => Polynomial.C (x j))) z.1).coeff z.2.val) := by
  funext z
  cases z with
  | mk a k =>
    cases a with
    | inl i =>
      by_cases hk : k.val=1 <;> simp [inputs,Circuit.evalMap,Wire.evalMap,Polynomial.coeff_X,hk,eq_comm]
    | inr j =>
      by_cases hk : k=0 <;> simp [inputs,Circuit.evalMap,Wire.evalMap,Polynomial.coeff_C,hk]

theorem correct (f : R →+* S) (c : Circuit R (I⊕J) Unit) (d : ℕ) (x : J → S) :
    (extract c d).evalMap f x ()=
      (c.evalMap (Polynomial.C.comp f)
        (Sum.elim (fun _ : I => Polynomial.X) (fun j => Polynomial.C (x j))) ()).coeff d := by
  change (PolynomialCircuit.compile d c).evalMap f ((inputs d).evalMap f x) ((),Fin.last d)=_
  rw [input_value,PolynomialCircuit.correct]
  rfl

variable {K : Type} [Field K] [Fintype I]

omit [Fintype I] in
theorem collapse_marked (c : Circuit K (I⊕J) Unit) :
    BoxTop.collapse (ReesCircuit.marked c)=
      c.evalMap (Polynomial.C.comp C)
        (Sum.elim (fun _ : I => Polynomial.X) (fun j => Polynomial.C (X j))) () := by
  have hh := BooleanSelectors.map_eval BoxTop.collapse (C.comp C) c
    (Sum.elim X (fun j : J => C (X j))) ()
  have hf : (BoxTop.collapse (I:=I)).comp (C.comp (C : K →+* MvPolynomial J K))=Polynomial.C.comp C := by
    ext r
    simp [BoxTop.collapse]
  have hx : (BoxTop.collapse (I:=I) (R:=MvPolynomial J K)) ∘ Sum.elim X (fun j : J => C (X j))=
      Sum.elim (fun _ : I => Polynomial.X) (fun j => Polynomial.C (X j)) := by
    funext a
    cases a <;> simp [BoxTop.collapse]
  simpa only [ReesCircuit.marked,hf,hx] using hh

theorem corner (c : Circuit K (I⊕J) Unit) (k : ℕ)
    (hp : ∀ i,(ReesCircuit.marked c).degreeOf i≤k) :
    (extract c (Fintype.card I*k)).evalMap C X ()=
      coeff (BoxTop.exponent k) (ReesCircuit.marked c) := by
  rw [correct,← collapse_marked,BoxTop.coefficient _ k hp]

#print axioms cost
#print axioms correct
#print axioms corner

end Paper7.MarkerExtraction

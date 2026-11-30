import Paper7.GlobalBridgeIntegral
import Paper7.AlgebraCircuitTopology
import Paper7.AlgebraNativeApproximation

/-! The finite systems are formed from the actual bounded gate tapes
over each finite ring. The integral and algebraic outputs have the same
gate topology and the same requested formal coefficient slots. -/
noncomputable section
namespace Paper7.GlobalBridge.Programs
open NativeTopology BalancedFactors SharedCircuit MvPolynomial Integral
open scoped Classical

def param (g:Shape m n) (u:Fin m→₀ℕ):MvPolynomial (Slot n) ℤ:=
  coeff u (polynomial g (X:Slot n→MvPolynomial (Slot n) ℤ))
theorem param_value {R:Type} [CommRing R] (g:Shape m n) (t:Slot n→R) (u:Fin m→₀ℕ):
    at_ t (param g u)=coeff u (polynomial g t):=by
  let φ:=eval₂Hom (Int.castRingHom R) t
  change φ (coeff u (polynomial g X))=_
  rw [←coeff_map]
  unfold polynomial;rw [run_natural]
  have hx:(map φ)∘(X:Fin m→MvPolynomial (Fin m) (MvPolynomial (Slot n) ℤ))=X:=by funext i;simp
  have ht:(map φ:MvPolynomial (Fin m) (MvPolynomial (Slot n) ℤ)→+*_)∘(C∘X)=C∘t:=by funext i;simp [φ]
  rw [hx,ht]

def actual {R:Type} [CommRing R] (prog:Program (Node (Bare m R)) n) (out:Ref (Bare m R) n):MvPolynomial (Fin m) R:=
  out.value (Sum.elim X C) (prog.run (Node.value (Sum.elim X C)))

def equations {J:Type} (g:Shapes m budget) (slots:J→Fin m→₀ℕ) (z:J→ℤ) (j:J):
    MvPolynomial (Slot g.1.val) ℤ:=param g.2 (slots j)-C (z j)

theorem solved {J R:Type} [CommRing R] (g:Shapes m budget) (slots:J→Fin m→₀ℕ) (z:J→ℤ) (t:Slot g.1.val→R):
    Solves (equations g slots z) t ↔ ∀j,coeff (slots j) (polynomial g.2 t)=(z j:R):=by
  unfold Solves equations
  have h (j:J):at_ t (param g.2 (slots j)-C (z j))=at_ t (param g.2 (slots j))-(z j:R):=by
    unfold at_;rw [eval₂_sub,eval₂_C];rfl
  simp_rw [h,param_value,sub_eq_zero]

theorem circuit {J:Type} (m budget:ℕ) (slots:J→Fin m→₀ℕ) (z:J→ℤ)
    (supply:∀k:ℕ,∃q≥k,∃n≤budget,∃p:Program (Node (Bare m (ZMod (2^q)))) n,∃o:Ref (Bare m (ZMod (2^q))) n,
       ∀j,coeff (slots j) (actual p o)=(z j:ZMod (2^q))):
    ∃n≤budget,∃g:Shape m n,∃x:Slot n→ℤ_[2],∃y:Slot n→AlgebraicClosure ℚ,
      (∀j,coeff (slots j) (actual (instantiate g x).1 (instantiate g x).2)=(z j:ℤ_[2])) ∧
      (∀j,coeff (slots j) (actual (instantiate g y).1 (instantiate g y).2)=(z j:AlgebraicClosure ℚ)):=by
  obtain ⟨g,⟨x,px⟩,y,py⟩:=cofinal (fun g:Shapes m budget=>Slot g.1.val) (fun g=>equations g slots z) (by
    intro k;obtain ⟨q,hq,n,hn,p,o,go⟩:=supply k
    let u:Shapes m budget:=⟨⟨n,by omega⟩,shapeOf p o⟩
    refine ⟨q,hq,u,paramsOf p o,(solved u slots z _).mpr ?_⟩
    intro j;have eq:polynomial u.2 (paramsOf p o)=actual p o:=freeze p o X C
    rw [eq];exact go j)
  refine ⟨g.1,by have:=g.1.isLt;omega,g.2,x,y,?_,?_⟩
  · intro j;have eq:actual (instantiate g.2 x).1 (instantiate g.2 x).2=polynomial g.2 x:=instantiate_run _ _ X C
    rw [eq];exact (solved g slots z x).mp px j
  · intro j;have eq:actual (instantiate g.2 y).1 (instantiate g.2 y).2=polynomial g.2 y:=instantiate_run _ _ X C
    rw [eq];exact (solved g slots z y).mp py j
end Paper7.GlobalBridge.Programs
#print axioms Paper7.GlobalBridge.Programs.circuit

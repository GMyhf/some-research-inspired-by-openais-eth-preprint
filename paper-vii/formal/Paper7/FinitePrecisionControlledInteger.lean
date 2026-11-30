import Paper7.FinitePrecisionGuardedControl
import Paper7.FinitePrecisionControlledProgram

/-! Clear only public odd denominators at the actual output modulus.
The resulting integer polynomial still takes the original atomic inputs;
this does not divide them or make their individual digits available. -/

namespace Paper7.CorrelatedDegree

open MvPolynomial TruncatedProbeMenu FinitePrecision

theorem integer_lift {I : Type} (w : ℕ) (Q : MvPolynomial I Base) :
    ∃P : MvPolynomial I ℤ,∀x : I→ℤ,
      reduce w (eval (fun i=>(x i:Base)) Q)=(eval x P : Word w) := by
  induction Q using MvPolynomial.induction_on with
  | C a=>
    refine ⟨C ((reduce w a).val : ℤ),fun x=>?_⟩
    simp only [eval_C,Int.cast_natCast,ZMod.natCast_zmod_val]
  | add P Q ih jh=>
    obtain ⟨P,hP⟩:=ih
    obtain ⟨Q,hQ⟩:=jh
    exact ⟨P+Q,fun x=>by rw [map_add,map_add,map_add,hP x,hQ x,Int.cast_add]⟩
  | mul_X P i ih=>
    obtain ⟨P,hP⟩:=ih
    refine ⟨P*X i,fun x=>?_⟩
    simp only [map_mul,eval_X,map_intCast,hP x,Int.cast_mul]

theorem Guarded.integer_polynomial {I S : Type} (raw : I→S→ℤ) (c : ℕ) (G : S→Prop)
    (w : ℕ) (P : MvPolynomial I ℤ) :
    Guarded (fun i s=>(raw i s : Base)) c G w (fun s=>(eval (fun i=>raw i s) P : Word w)) := by
  induction P using MvPolynomial.induction_on with
  | C a=>simpa only [eval_C,map_intCast] using (Guarded.constant (raw:=fun i s=>(raw i s:Base)) (c:=c) G w (a:Base))
  | add P Q ih jh=>simpa only [map_add,Int.cast_add] using ih.add jh
  | mul_X P i ih=>
    simpa only [map_mul,eval_X,map_intCast,Int.cast_mul] using
      ih.mul (Guarded.input (raw:=fun i s=>(raw i s:Base)) (c:=c) G w i)

theorem Controlled.integer_polynomial {I S : Type} (raw : I→S→ℤ) (c : ℕ)
    (w : ℕ) (P : MvPolynomial I ℤ) :
    Controlled raw c [] w (fun s=>(eval (fun i=>raw i s) P : Word w)) := by
  induction P using MvPolynomial.induction_on with
  | C a=>simpa only [eval_C] using (Controlled.constant (raw:=raw) (c:=c) [] w a)
  | add P Q ih jh=>simpa only [map_add,Int.cast_add] using ih.add jh
  | mul_X P i ih=>simpa only [map_mul,eval_X,Int.cast_mul] using ih.mul (Controlled.input (raw:=raw) (c:=c) w i)

#print axioms integer_lift
#print axioms Guarded.integer_polynomial
#print axioms Controlled.integer_polynomial

end Paper7.CorrelatedDegree

import Paper7.NativeMersenneAggregationCode

/-! Algebraic value and public-address legality of the same compiled
program, on the original full square and chart. -/
noncomputable section
namespace Paper7.NativeMersenne.Machine
open FinitePrecision NativePackets NativeCauchy WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped BigOperators

def factor (A:Type) [CommRing A] (a k:ℕ):A:=
  (∏i∈Finset.range k,∑b∈Finset.range (2*k),mode (origin a) (rootPoint a) (rowAnchor a i) 2 b (1:A))*
    ∏i∈Finset.range (2^a/2),fixedPin A (origin a) (rootPoint a) (otherColumn a i)

theorem odd_at (a i:ℕ):((2^a+1-2*i:ℕ):Word (a+1))=otherColumn a i:=by
  unfold otherColumn;congr 1;omega

theorem factors_eval {A:Type} [CommRing A] (K chosenRows H:Term l) (v:Fin l→ℕ) (r:Reg→A)
    (a:ℕ) (pos:0<a) (Kv:K.eval v=2^a) (Hv:H.eval v=2^a/2):
    (factors K chosenRows H |>.eval (origin a) (rootPoint a) v r) 1=factor A a (chosenRows.eval v):=by
  let C:=origin a;let T:=rootPoint a;let z:=chosenRows.eval v
  let ev (i:ℕ):A:=∑b∈Finset.range (2*z),mode C T (rowAnchor a i) 2 b 1
  let od (i:ℕ):A:=fixedPin A C T (otherColumn a i)
  let s:=Function.update r (1:Reg) (1:A)
  let st:=(Script.each chosenRows (evenStep K.up (last l) (twice chosenRows.up))).eval C T v s
  have even:st 1=∏i∈Finset.range z,ev i:=by
    apply runPrefix z _ s (fun j (x:Reg→A)=>x 1=∏i∈Finset.range j,ev i)
    · simp [s]
    · intro j _ x hx;rw [even_eval,Finset.prod_range_succ,hx]
      simp only [Term.lifted,last_value,twice,Term.times_value,Term.eval,Kv,ev,z,rowAnchor]
  have all_:(Script.each H (oddStep K.up (last l)) |>.eval C T v st) 1=
      (∏i∈Finset.range z,ev i)*∏i∈Finset.range (H.eval v),od i:=by
    apply runPrefix (H.eval v) _ st (fun j (x:Reg→A)=>x 1=(∏i∈Finset.range z,ev i)*∏i∈Finset.range j,od i)
    · simpa using even
    · intro j hj x hx;rw [odd_eval,Term.lifted,last_value,Kv,odd_at,Finset.prod_range_succ,hx,mul_assoc]
      have range_:2*j+1<2^a:=by rw [Hv] at hj;omega
      simp only [od,fixedPin,T,local_bit a j pos range_]
  change ((Script.each H (oddStep K.up (last l))).eval C T v ((Script.each chosenRows (evenStep K.up (last l) (twice chosenRows.up))).eval C T v (Function.update r 1 ((1:A)*1)))) 1=_
  rw [mul_one];simpa only [Hv,factor] using all_

theorem aggregate_eval {A:Type} [CommRing A] (K chosenRows H P:Term l) (v:Fin l→ℕ) (r:Reg→A)
    (a:ℕ) (pos:0<a) (Kv:K.eval v=2^a) (Hv:H.eval v=2^a/2):
    (aggregate K chosenRows H P |>.eval (origin a) (rootPoint a) v r) 0=
      (factor A a (chosenRows.eval v))^(P.eval v):=by
  let F:=factor A a (chosenRows.eval v)
  let r':=(factors K chosenRows H).eval (origin a) (rootPoint a) v r
  let start:=Function.update r' (0:Reg) (1:A)
  have f:r' 1=F:=factors_eval _ _ _ v r a pos Kv Hv
  have eq_:(Script.each P (.arith .mul (some 0) (some 1) 0) |>.eval (origin a) (rootPoint a) v start) 0=F^(P.eval v) ∧
      (Script.each P (.arith .mul (some 0) (some 1) 0) |>.eval (origin a) (rootPoint a) v start) 1=F:=by
    apply runPrefix (P.eval v) _ start (fun j (x:Reg→A)=>x 0=F^j ∧ x 1=F)
    · simp [start,f]
    · intro j _ x hx;simp [Script.eval,fetch,value,hx.1,hx.2,pow_succ]
  change ((Script.each P (.arith .mul (some 0) (some 1) 0)).eval (origin a) (rootPoint a) v (Function.update r' 0 ((1:A)*1))) 0=_
  rw [mul_one];exact eq_.1

theorem same_total (A:Type) [CommRing A] (a j P:ℕ):
    (factor A a (2^j-1))^P=total A j (origin a) (rootPoint a) (evenBank P j a) (oddBank P a):=by
  unfold total;dsimp only [evenBank,oddBank];rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  congr 1;unfold factor
  have even (i:ℕ):(∑b:Fin (2*(2^j-1)),mode (origin a) (rootPoint a) (rowAnchor a i) 2 b.val (1:A))=
      ∑b∈Finset.range (2*(2^j-1)),mode (origin a) (rootPoint a) (rowAnchor a i) 2 b (1:A):=
    Fin.sum_univ_eq_sum_range (fun b:ℕ=>mode (origin a) (rootPoint a) (rowAnchor a i) 2 b (1:A)) _
  simp_rw [even]
  rw [Fin.prod_univ_eq_prod_range (fun i:ℕ=>∑b∈Finset.range (2*(2^j-1)),mode (origin a) (rootPoint a) (rowAnchor a i) 2 b (1:A)),
    Fin.prod_univ_eq_prod_range (fun i:ℕ=>fixedPin A (origin a) (rootPoint a) (otherColumn a i))]

theorem legal (K chosenRows H P:Term l) (v:Fin l→ℕ) (a:ℕ) (pos:0<a)
    (Kv:K.eval v=2^a):
    (aggregate K chosenRows H P).valid (a+1) (rootPoint a).val v:=by
  have side:1<2^a:=one_lt_pow₀ (by decide) pos.ne'
  simp only [aggregate,factors,Script.valid,true_and,root_val a pos]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i _;simp only [evenStep,Script.valid,rowModes,true_and,and_true]
    intro b _;simp only [Term.lifted,even_value,last_value,Kv,pow_succ];omega
  · intro i _;simp only [oddStep,Script.valid,and_true,odd_value,Term.lifted,last_value,Kv,
      Term.eval,ite_self,pow_succ];omega
  · intro _ _;trivial

end Paper7.NativeMersenne.Machine
#print axioms Paper7.NativeMersenne.Machine.aggregate_eval
#print axioms Paper7.NativeMersenne.Machine.legal

import Paper7.GlobalTaylorLocalPolynomial
import Paper7.GlobalTaylorDyadic

/-! On every positively scaled integral direction, the actual rational run
is legal. Its difference from the finite Taylor jet has valuation at least
(cap+1) times the valuation of the scaled variable. No bound on the
formal degree of the original rational expression is used. -/
noncomputable section
namespace Paper7.GlobalTaylor.Local
open SharedCircuit NumericalPrecision Dyadic Polynomial
open scoped Polynomial
variable {I:Type}

theorem read_rat {n:ℕ} (x:I→ℚ) (v:Fin n→ℚ) (w:Wire I n):read x v w=w.value x v:=by
  cases w <;>rfl

theorem actual_exec {n:ℕ} (x:I→ℚ) (p:Program (Gate I) n) (good:legal x p):Exec x p (run x p):=by
  induction p with
  | empty=>exact Exec.empty
  | push p g ih=>
    apply Exec.push (ih good.1);cases g with
    | inv a=>change read x (run x p) a*(a.value x (run x p))⁻¹=1;rw [read_rat];exact mul_inv_cancel₀ good.2
    | add a b|sub a b|mul a b=>simp only [Step,value,read_rat]

theorem numeric_legal {n:ℕ} (p:Program (Gate I) n) (orig:legal 0 p) (dir:I→ℤ) (t:ℚ) (near:At rational 1 t):
    legal (input dir (Q p) t) p:=by
  induction p generalizing t with
  | empty=>trivial
  | push p g ih=>
    let d:=D (run 0 p) g
    let z:ℚ:=(d:ℚ)*t
    have scale:input dir (Q (p.push g)) t=input dir (Q p) z:=by funext i;simp only [input,Q,z,d,Nat.cast_mul];ring
    have scaled:At rational 1 z:=by simpa only [Int.zero_add] using at_mul rational (whole_nat rational d) near
    have old:=ih orig.1 z scaled
    rw [scale];refine ⟨old,?_⟩
    cases g with
    | add a b|sub a b|mul a b=>trivial
    | inv a=>
      let c:=a.value 0 (run 0 p)
      let x:=input dir (Q p) z
      let P:=wireP dir (Q p) (model dir p) a
      have fitted:=wire_fits dir (Q p) z _ _ _ (fits_run dir p orig.1 z _ (actual_exec x p old)) a
      rw [read_rat] at fitted
      have de:=denom_inverse t c P (a.value x (run x p)) orig.2 fitted
      change a.value x (run x p)≠0
      intro h;rw [h,mul_zero,zero_mul] at de;exact bot_ne rational t near _ de

theorem register_near {n:ℕ} (p:Program (Gate I) n) (orig:legal 0 p) (dir:I→ℤ) (t:ℚ) {r:ℤ}
    (hr:1≤r) (near:At rational r t) (i:Fin n):
    At rational r (run (input dir (Q p) t) p i-run 0 p i):=by
  let x:=input dir (Q p) t;let P:=model dir p i
  have ht:=at_mono rational hr near
  have good:=numeric_legal p orig dir t ht
  have eq_:=fits_run dir p orig t _ (actual_exec x p good) i
  change (run x p i-run 0 p i)*val t (bot P)=t*val t P.a at eq_
  have mul_:=at_mul rational near (val_integral rational t (at_mono rational (by omega:0≤r) near) P.a)
  have div_:=at_div rational mul_ (bot_value rational t ht P)
  rw [←eq_,mul_div_cancel_right₀ _ (bot_ne rational t ht P)] at div_
  simpa only [Int.add_zero,Int.sub_zero] using div_

theorem numeric_remainder {n:ℕ} (p:Program (Gate I) n) (orig:legal 0 p) (dir:I→ℤ) (t:ℚ) {r:ℤ}
    (hr:1≤r) (near:At rational r t) (cap:ℕ) (i:Fin n):
    let x:=input dir (Q p) t
    Error rational (((cap+1:ℕ):ℤ)*r) (jetValue x (jet cap p i)) (run x p i):=by
  let x:=input dir (Q p) t;let P:=model dir p i;let j:=jet cap p i
  let N:=numerator dir (Q p) j.tail
  have ht:=at_mono rational hr near
  have whole:=at_mono rational (by omega:0≤r) near
  have good:=numeric_legal p orig dir t ht
  have fit:=fits_run dir p orig t _ (actual_exec x p good) i
  change (run x p i-run 0 p i)*val t (bot P)=t*val t P.a at fit
  have out:jetValue x j=run 0 p i+val t N:=by
    rw [eval_numerator _ _ _ _ (at_radius cap p i).clean]
    change (jet cap p i).origin+_=run 0 p i+_;rw [congrFun (origins cap p) i]
  obtain ⟨W,hW⟩:=tail_dvd dir p orig i cap
  change errorPoly N P=X^(cap+1)*W at hW
  have eq_: (jetValue x j-run x p i)*val t (bot P)=t^(cap+1)*val t W:=by
    have e:=congrArg (val t) hW;simp only [errorPoly,map_sub,map_mul,map_pow,val_X] at e
    rw [out];linear_combination e-fit
  have priced:=at_mul rational (whole_pow rational near (cap+1)) (val_integral rational t whole W)
  have div_:=at_div rational priced (bot_value rational t ht P)
  rw [←eq_,mul_div_cancel_right₀ _ (bot_ne rational t ht P)] at div_
  simpa only [Int.add_zero,Int.sub_zero] using div_

theorem scale_value {q:ℕ} (hq:0<q) (h:ℕ):rational ((2:ℚ)^h/q)=((h:ℤ)-(padicValNat 2 q:ℤ):ℤ):=by
  rw [div_eq_mul_inv,rational.map_mul,pow_value rational normalized,rational.map_inv,rational_natural _ hq.ne']
  rw [←WithTop.LinearOrderedAddCommGroup.coe_neg,←WithTop.coe_add,sub_eq_add_neg]

theorem ordinary_input (dir:I→ℤ) {q:ℕ} (hq:0<q) (h:ℕ):
    input dir q ((2:ℚ)^h/q)=fun i=>(2:ℚ)^h*(dir i:ℚ):=by
  funext i;unfold input;rw [mul_div_cancel₀ _ (by exact_mod_cast hq.ne')]

end Paper7.GlobalTaylor.Local
#print axioms Paper7.GlobalTaylor.Local.numeric_remainder
#print axioms Paper7.GlobalTaylor.Local.numeric_legal

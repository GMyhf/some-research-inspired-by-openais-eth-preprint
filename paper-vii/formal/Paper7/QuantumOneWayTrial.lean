import Paper7.QuantumSamplerPeak

/-! A trial advances the one-way fair tape only while its dyadic
interval is undecided. Its continuations receive all unread bits.
The finite counting identity applies even when the number read depends
on the supplied prefix. -/
noncomputable section
namespace Paper7.QuantumOneWay
open QuantumSurd QuantumDyadic
theorem headed (t:ℕ):coins (t+1)=(coins t).map (false::·)++(coins t).map (true::·):=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    change (coins (t+1)).flatMap (fun w=>[w++[false],w++[true]])=_
    conv_lhs=>rw [ih,List.flatMap_append,List.flatMap_map,List.flatMap_map]
    change _=((coins t).flatMap (fun w=>[w++[false],w++[true]])).map (false::·)++
      ((coins t).flatMap (fun w=>[w++[false],w++[true]])).map (true::·)
    rw [List.map_flatMap,List.map_flatMap];rfl
def avg (k:ℕ) (f:List Bool→ℝ):ℝ:=((coins k).map f).sum/2^k
theorem at_zero (f:List Bool→ℝ):avg 0 f=f []:=by simp [avg,coins]
theorem next (k:ℕ) (f:List Bool→ℝ):
    avg (k+1) f=(avg k (fun w=>f (false::w))+avg k (fun w=>f (true::w)))/2:=by
  unfold avg;rw [headed,List.map_append,List.sum_append,List.map_map,List.map_map,pow_succ];simp only [Function.comp_def];ring
theorem constant (k:ℕ) (r:ℝ):avg k (fun _=>r)=r:=by
  induction k with | zero=>exact at_zero _ | succ k ih=>rw [next,ih];ring
def attempt (p a:Pair) (f:Decision→List Bool→A) (t j:ℕ):ℕ→List Bool→A
  | 0,w=>f (cell p a t j) w
  | c+1,w=>match cell p a t j with
    | .zero=>f .zero w
    | .one=>f .one w
    | .more=>match w with | []=>f .more [] | b::bs=>attempt p a f (t+1) (2*j+b.toNat) c bs
theorem stopped (p a:Pair) (t j:ℕ) (d:Decision) (known:cell p a t j=d) (done:d≠.more) (w:List Bool):walk p a t j w=d:=by
  cases w with
  | nil=>exact known
  | cons b w=>cases d <;>simp_all [walk]
theorem factor (p a:Pair) (f:Decision→List Bool→ℝ) (g:Decision→ℝ) (base:ℕ)
    (future:∀d k,base≤k→avg k (f d)=g d) (c t j k:ℕ) (room:base+c≤k):
    avg k (attempt p a f t j c)=avg c (fun w=>g (walk p a t j w)):=by
  induction c generalizing t j k with
  | zero=>rw [at_zero];exact future _ _ (by omega)
  | succ c ih=>
    cases h:cell p a t j with
    | zero=>
      have e:attempt p a f t j (c+1)=f .zero:=by funext w;simp [attempt,h]
      simp_rw [e,stopped p a t j .zero h (by decide),constant];exact future _ _ (by omega)
    | one=>
      have e:attempt p a f t j (c+1)=f .one:=by funext w;simp [attempt,h]
      simp_rw [e,stopped p a t j .one h (by decide),constant];exact future _ _ (by omega)
    | more=>
      cases k with
      | zero=>omega
      | succ k=>
        rw [next k,next c]
        simp only [attempt,h,walk]
        rw [ih _ _ k (by omega),ih _ _ k (by omega)]
#print axioms factor
end Paper7.QuantumOneWay
end

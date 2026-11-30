import Paper7.CircuitOracleRelativeDecodedNP
import Paper7.CircuitLanguageDecoderPartialFamily

namespace Paper7.CircuitLanguages.Relativized.Complexity
open Preparation Counter ReductionLanguages Filter Asymptotics

def On (A : Word→Bool) (M : Relativized.Machine q k) (F L : Language) (T : ℕ→ℕ):=
  ∀x,F x→∃t≤T x.1,let C:=M.execute A 0 (M.initial x) t
    M.command C=.halt ∧ (M.readout C=true↔L x)
def StrongOn (A : Word→Bool) (F L : Language):=∀ε : ℝ,0<ε→∃q k,∃M : Relativized.Machine q k,∃T,
  On A M F L T ∧ ∀ᶠn : ℕ in atTop,(T n:ℝ)≤(2:ℝ)^((n:ℝ)^ε)

theorem compressed (weak : W A) (L F : Language) (member : Complexity.NP A L)
    (family : ∀k : ℕ,Nonempty (Decoder.Compression F k)):StrongOn A F L:=by
  intro ε pos
  obtain ⟨k,hk⟩:=exists_nat_gt (2/ε)
  obtain ⟨P⟩:=family k
  let K:=fun x=>L (P.decoder.value x)
  obtain ⟨_,_,S,T,solver,small⟩:=weak K (Decoded.complete P.decoder L member)
  obtain ⟨C,cap⟩:=Cost.weak_envelope T small
  let time:=fun n=>P.price n+1+C*2^(P.factor*Fields.root k n+P.offset)
  refine ⟨_,_,Handoff.call P.encoder P.output S,time,?_,?_⟩
  · intro x good
    let z:=P.description x
    obtain ⟨t,lt,ok,head,file⟩:=P.prints x good
    obtain ⟨u,lu,done,correct⟩:=solver z
    obtain ⟨v,lv,halt,answer⟩:=Handoff.called P.encoder P.output S A x z t u ok head file done
    have upper:=lu.trans ((cap z.1).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by decide) (P.short x good))))
    have same:K z↔L x:=by change L (P.decoder.value (P.description x))↔L x;rw [P.restore x good]
    exact ⟨v,lv.trans (Nat.add_le_add (Nat.add_le_add_right lt 1) upper),halt,(congrArg (fun b:Bool=>b=true) answer).to_iff.trans (correct.trans same)⟩
  · obtain ⟨a,b,limit⟩:=Cost.prepared_root P.polynomial k C P.factor P.offset
    have kp:0<((k+1:ℕ):ℝ):=by positivity
    have low:(((k+1:ℕ):ℝ))⁻¹<ε:=by
      rw [inv_lt_iff_one_lt_mul₀ kp];push_cast
      have le:=(div_lt_iff₀ pos).mp hk;nlinarith
    have sm:=(Cost.root_budget k a b (Eventually.of_forall limit)).trans_isLittleO (powers_small low)
    filter_upwards [logarithm_to_power ε sm] with n final_
    exact (show (time n:ℝ)≤(time n:ℝ)+1 by linarith).trans final_

theorem pull (D : Decider) (out : Fin D.k) (f : Input→Input) (P : ℕ→ℕ) (M : Relativized.Machine q k)
    (K : Language) (T : ℕ→ℕ) (printed : PrintsWithin D out f P) (solves : Relativized.DecidesWithin M A K T) (x : Input):
    ∃t≤P x.1+1+T (f x).1,let R:=(Handoff.call D out M).execute A 0 ((Handoff.call D out M).initial x) t
      (Handoff.call D out M).command R=.halt ∧ ((Handoff.call D out M).readout R=true ↔ K (f x)):=by
  obtain ⟨u,hu,stop,head,bits⟩:=printed x
  obtain ⟨s,hs,last,answer⟩:=solves (f x)
  obtain ⟨t,ht,done,agree⟩:=Handoff.called D out M A x (f x) u s stop head bits last
  exact ⟨t,by omega,done,(congrArg (fun b:Bool=>b=true) agree).to_iff.trans answer⟩

end Paper7.CircuitLanguages.Relativized.Complexity
#print axioms Paper7.CircuitLanguages.Relativized.Complexity.compressed

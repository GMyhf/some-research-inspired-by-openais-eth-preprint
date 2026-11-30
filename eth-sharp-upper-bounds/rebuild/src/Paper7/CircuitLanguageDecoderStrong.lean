import Paper7.CircuitLanguageDecoderNP
import Paper7.CircuitLanguageUnaryStrong

/-! Arbitrary lossless polynomial-time descriptions on any specified
input family. The encoder, decoder, solver and constants may depend
on the chosen positive root exponent. No enumeration or recognizer
for the family and no effective choice across exponents is required. -/
namespace Paper7.CircuitLanguages.Preparation.Decoder
open Relativized Counter ReductionLanguages WordSimulation.MultiTape Filter Asymptotics

structure Compression (F : Language) (k : ℕ) where
  encoder : Decider
  output : Fin encoder.k
  description : Input→Input
  price : ℕ→ℕ
  polynomial : PolyBound price
  prints : ∀x,F x→At encoder output x (description x) (price x.1)
  decoder : Reader
  restore : ∀x,F x→decoder.value (description x)=x
  factor : ℕ
  offset : ℕ
  short : ∀x,F x→(description x).1≤factor*Fields.root k x.1+offset

def DecidesOn (D : Decider) (F L : Language) (T : ℕ→ℕ) :=
  ∀x,F x→∃t≤T x.1,let C:=run D.machine (D.initial x) t
    D.stopped C ∧ (C.register D.accept=true ↔ L x)
def StrongOn (F L : Language) :=
  ∀ε : ℝ,0<ε→∃D : Decider,∃T : ℕ→ℕ,DecidesOn D F L T ∧
    ∀ᶠn in atTop,(T n:ℝ)≤(2:ℝ)^((n:ℝ)^ε)

theorem compressed (W : WeakNP) (L F : Language) (member : NP L) (family : ∀k : ℕ,Nonempty (Compression F k)) :
    StrongOn F L := by
  intro ε pos
  obtain ⟨k,hk⟩:=exists_nat_gt (2/ε)
  obtain ⟨P⟩:=family k
  let K:=fun x=>L (P.decoder.value x)
  obtain ⟨S,U,solver,weak⟩:=W K (complete P.decoder L member)
  obtain ⟨C,cap⟩:=Cost.weak_envelope U weak
  let T:=fun n=>P.price n+1+C*2^(P.factor*Fields.root k n+P.offset)
  refine ⟨call P.encoder P.output S,T,?_,?_⟩
  · intro x good
    let z:=P.description x
    obtain ⟨t,lt,ok,head,file⟩:=P.prints x good
    obtain ⟨u,lu,done,correct⟩:=solver z
    obtain ⟨v,lv,halt,answer⟩:=called P.encoder P.output S x (Fields.bits z) t u ok head
      (by simpa only [Fields.word_bits] using file) (by simpa only [Fields.word_bits] using done)
    rw [Fields.word_bits] at answer
    have upper:=lu.trans ((cap z.1).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by decide) (P.short x good))))
    have same : K z↔L x:=by change L (P.decoder.value (P.description x))↔L x;rw [P.restore x good]
    exact ⟨v,lv.trans (Nat.add_le_add (Nat.add_le_add_right lt 1) upper),halt,(congrArg (fun b:Bool=>b=true) answer).to_iff.trans (correct.trans same)⟩
  · obtain ⟨a,b,limit⟩:=Cost.prepared_root P.polynomial k C P.factor P.offset
    have kp : 0<((k+1:ℕ):ℝ):=by positivity
    have low : (((k+1:ℕ):ℝ)⁻¹)<ε := by
      rw [inv_lt_iff_one_lt_mul₀ kp]
      push_cast
      have le:=(div_lt_iff₀ pos).mp hk
      nlinarith
    have small:=(Cost.root_budget k a b (Eventually.of_forall limit)).trans_isLittleO (powers_small low)
    filter_upwards [logarithm_to_power ε small] with n cap'
    exact (show (T n:ℝ)≤(T n:ℝ)+1 by linarith).trans cap'

end Paper7.CircuitLanguages.Preparation.Decoder
#print axioms Paper7.CircuitLanguages.Preparation.Decoder.compressed

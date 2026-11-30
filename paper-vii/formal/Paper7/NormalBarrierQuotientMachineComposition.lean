import Paper7.NormalBarrierQuotientArchiveComposition
import Paper7.NativeDfsPolynomialChoice

/-! Composition through a short real tape preserves independent time
and space factors. This includes a polynomial worker before or after an
exponential computation and conditioning on an actual single-bit file. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.ScaledRounds
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem polynomial {α : Type} {s y : α→Word} (p : Computes s y) : Runs s y (fun _=>1) (fun _=>1) := by
  obtain ⟨D,o,A,e,go⟩ := p;exact ⟨D,o,A,e,fun x=>by simpa only [Nat.one_mul] using go x⟩

theorem compose {α : Type} {s m y : α→Word} {t₁ w₁ t₂ w₂ T W : α→ℕ}
    (first : Runs s m t₁ w₁) (last_ : Runs m y t₂ w₂)
    (clock : ∀x,0<T x) (left : ∀x,t₁ x≤T x) (right : ∀x,t₂ x≤T x)
    (lspace : ∀x,w₁ x≤W x) (rspace : ∀x,w₂ x≤W x)
    (H h : ℕ) (short : ∀x,(m x).length≤H*((s x).length+1)^h) : Runs s y T W := by
  obtain ⟨D,o,A,a,begin⟩ := first;obtain ⟨M,m',B,b,ending⟩ := last_
  have price : PolyBound (fun n=>A*(n+1)^a+1+B*(H*(n+1)^h+1)^b) := by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,pay⟩ := price;refine ⟨call D o M,Preparation.slot o m',C,c,?_⟩;intro x
  let n:=(s x).length
  let I:=A*(n+1)^a
  let J:=B*((m x).length+1)^b
  let P:=C*(n+1)^c
  obtain ⟨t,ct,one⟩ := begin x;obtain ⟨u,cu,two⟩ := ending x
  obtain ⟨v,cv,both⟩ := FileCall.executed D o M m' _ _ _ t u (w₁ x*I) (w₂ x*J) one two
  have cap : I+1+J≤P := (Nat.add_le_add_left (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.succ_le_succ (short x)) b)) _).trans (pay n)
  have charge : t+1+u≤T x*P := calc
    _ ≤ T x*I+T x*1+T x*J := Nat.add_le_add (Nat.add_le_add (ct.trans (Nat.mul_le_mul_right I (left x))) (by simpa using clock x))
      (cu.trans (Nat.mul_le_mul_right J (right x)))
    _ ≤ _ := by rw [←Nat.mul_add,←Nat.mul_add];exact Nat.mul_le_mul_left _ cap
  exact ⟨v,cv.trans charge,space_mono both (max_le (Nat.mul_le_mul (lspace x) (by omega : I≤P)) (Nat.mul_le_mul (rspace x) (by omega : J≤P)))⟩

theorem before_poly {α : Type} {s m y : α→Word} {T W : α→ℕ} (first : Computes s m) (last_ : Runs m y T W)
    (clock : ∀x,0<T x) (room : ∀x,0<W x) : Runs s y T W := by
  obtain ⟨A,e,bd⟩ := first.size_bound
  exact compose (polynomial first) last_ clock clock (fun _=>le_rfl) room (fun _=>le_rfl) A e bd

theorem after_poly {α : Type} {s m y : α→Word} {T W : α→ℕ} (first : Runs s m T W) (last_ : Computes m y)
    (clock : ∀x,0<T x) (room : ∀x,0<W x)
    (H h : ℕ) (short : ∀x,(m x).length≤H*((s x).length+1)^h) : Runs s y T W :=
  compose first (polynomial last_) clock (fun _=>le_rfl) clock (fun _=>le_rfl) room H h short

end Paper7.NormalBarrier.QuotientRecovery.ScaledRounds
#print axioms Paper7.NormalBarrier.QuotientRecovery.ScaledRounds.compose
#print axioms Paper7.NormalBarrier.QuotientRecovery.ScaledRounds.after_poly


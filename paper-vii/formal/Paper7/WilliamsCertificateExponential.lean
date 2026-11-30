import Paper7.WilliamsCertificateExponentialFee
import Paper7.WilliamsCertificatePolynomial

/-! One all-size raw SAT machine handles all guessed descriptions. The time degree
of preprocessing is fixed before the witness exponent is selected. The finite
offset absorbs every exceptional input length. -/
noncomputable section
namespace Paper7.WilliamsCertificate
open WilliamsHierarchy WilliamsTableau NativeDfsControl NativeDfsControl.Files CircuitLanguages
open CircuitLanguages.Preparation CountCompiler ReductionLanguages WordSimulation.MultiTape CircuitEncoding Filter
theorem exponential_transfer (G:ExactWidth.RawCircuits) (p:WilliamsHierarchy.Program) (A:ℕ) (pos:0<A) (L:Language)
    (correct:∀x:Word,p.acceptsWithin (CircuitLanguages.Fields.word x) (2^(A*(x.length+1)))↔L (CircuitLanguages.Fields.word x))
    (easy:SmallWitnesses p A pos):
    ∃q:WilliamsHierarchy.Program,∃T:ℕ→ℕ,q.Decides L T ∧ ∀ᶠn:ℕ in atTop,T n≤2^n:=by
  obtain ⟨f,reader,law⟩:=read_guess;obtain ⟨c⟩:=Batch.compiler p A pos f reader
  obtain ⟨D,K,e,rate,sub,solve⟩:=G
  obtain ⟨W,b,generate⟩:=shifted_prepare
  obtain ⟨J,jp,budget⟩:=scaled_clock A pos rate sub K e c.K c.e W b
  obtain ⟨H,avail⟩:=all_fees p A pos easy J jp
  let S:=fun n:ℕ=>2^(n/J+H)
  have identifies:=same_language p A pos L correct f law S (fun x yes=>avail x ((correct x).mpr yes))
  obtain ⟨V,do_⟩:=mounted p A pos f c D K e rate S (fun q _=>solve _ _)
  obtain ⟨P,o,B,d,prep⟩:=generate J jp H
  let setup:=fun n:ℕ=>B*(n+1)^d+1+W*(allowance J H n+1)^b
  let cost:=fun n:ℕ=>price c.K c.e n (S n)
  let check:=fun n:ℕ=>cost n+1+K*(cost n+1)^e*2^(rate (width A n))+5
  obtain ⟨Q,dec⟩:=deployed p A pos f S setup check P o prep V (by
    intro q len;have g:=do_ q len;dsimp only at g ⊢;rw [len] at g;exact g)
  rw [identifies] at dec
  exact ⟨Q,fullFee setup S cost K e A rate,dec,budget H B d⟩

theorem exponential_histories (G:ExactWidth.RawCircuits):
    ∃L:Language,NE L ∧ ∃p:WilliamsHierarchy.Program,∃A:ℕ,∃h:0<A,
    (∀x:Word,p.acceptsWithin (CircuitLanguages.Fields.word x) (2^(A*(x.length+1)))↔L (CircuitLanguages.Fields.word x)) ∧
    ∃J:ℕ,0<J ∧ ∀N:ℕ,∃x:Word,N≤x.length ∧ L (CircuitLanguages.Fields.word x) ∧
      ∀C:Circuit (Fin (witnessWidth p A x.length)),witnessed p A h x C→2^(x.length/J)<C.gates:=by
  classical
  obtain ⟨L,ne,lower⟩:=nondeterministic_time_hierarchy;obtain ⟨a,p,dec⟩:=ne;let A:=a+1
  have pos:0<A:=Nat.succ_pos _
  have correct (x:Word):p.acceptsWithin (CircuitLanguages.Fields.word x) (2^(A*(x.length+1)))↔L (CircuitLanguages.Fields.word x):=by
    apply largerClock p L (fun n=>2^(a*(n+1))) dec
    exact Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hard:¬SmallWitnesses p A pos:=fun h=>lower (exponential_transfer G p A pos L correct h)
  refine ⟨L,⟨a,p,dec⟩,p,A,pos,correct,?_⟩
  unfold SmallWitnesses at hard;simp only [eventually_atTop] at hard;push_neg at hard
  obtain ⟨J,jp,cert⟩:=hard;refine ⟨J,jp,?_⟩;intro N;obtain ⟨n,high,x,eq_,ok,all_⟩:=cert N
  subst n;refine ⟨x,high,(correct x).mp ok,?_⟩;intro C yes
  by_contra! le;exact all_ C le yes
end Paper7.WilliamsCertificate
#print axioms Paper7.WilliamsCertificate.exponential_histories

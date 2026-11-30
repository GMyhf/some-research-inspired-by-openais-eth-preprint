import Paper7.WilliamsCertificatePolynomialFee
import Paper7.WilliamsCertificatePrepare

/-! The SAT call is run after physically guessing the padded witness, parsing its
file, and printing the bad-address C1 circuit. The multiplier and all clocks of
the ordinary preprocessing phases are absorbed into the original-length bound. -/
noncomputable section
namespace Paper7.WilliamsCertificate
open WilliamsHierarchy WilliamsTableau NativeDfsControl NativeDfsControl.Files CircuitLanguages
open CircuitLanguages.Preparation CountCompiler ReductionLanguages WordSimulation.MultiTape CircuitEncoding Filter
theorem poly_transfer (G:ExactWidth.PolynomialCircuits) (p:WilliamsHierarchy.Program) (A:ℕ) (pos:0<A) (L:Language)
    (correct:∀x:Word,p.acceptsWithin (CircuitLanguages.Fields.word x) (2^(A*(x.length+1)))↔L (CircuitLanguages.Fields.word x))
    (easy:PolyWitnesses p A pos):
    ∃q:WilliamsHierarchy.Program,∃T:ℕ→ℕ,q.Decides L T ∧ ∀ᶠn:ℕ in atTop,T n≤2^n:=by
  obtain ⟨K,b,ease⟩:=easy
  obtain ⟨M,d,codec⟩:=bounds p A K b
  let S:=fun n:ℕ=>M*(n+1)^d
  have gs:PolyBound S:=⟨M,d,fun _=>le_rfl⟩
  obtain ⟨f,reader,law⟩:=read_guess
  have identifies:=same_language p A pos L correct f law S (by
    intro x good;obtain ⟨C,fit,yes⟩:=ease x ((correct x).mpr good);exact ⟨C,codec x.length C fit,yes⟩)
  obtain ⟨c⟩:=Batch.compiler p A pos f reader
  let cost:=fun n=>price c.K c.e n (S n)
  have poly:PolyBound cost:=by
    unfold cost price
    repeat' first|exact gs|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨k,capacity⟩:=polynomialFit A pos cost poly
  obtain ⟨D,Ksat,e,rate,sub,solve⟩:=G k
  obtain ⟨V,do_⟩:=mounted p A pos f c D Ksat e rate S (by
    intro q len;dsimp only
    let I:=q.instance_ A pos f;let w:=I.h+I.d;let C:=ExactWidth.instance_ c.V (CircuitLanguages.Fields.word I.source) w
    apply solve w C
    have raw: (Code.write C).length≤price c.K c.e q.x.length q.v.length:=(c.deploy q).2.1
    rw [len] at raw;exact raw.trans (capacity _))
  obtain ⟨P,o,B,j,prep⟩:=polynomial_prepare M d
  let setup:=fun n:ℕ=>B*(n+1)^j
  let check:=fun n:ℕ=>cost n+1+Ksat*(cost n+1)^e*2^(rate (width A n))+5
  obtain ⟨Q,dec⟩:=deployed p A pos f S setup check P o
    (fun x=>by obtain ⟨t,cap,good⟩:=prep x;exact ⟨t,cap,_,good⟩) V (by
      intro q len;have h:=do_ q len;dsimp only at h ⊢;rw [len] at h;exact h)
  rw [identifies] at dec
  exact ⟨Q,fullFee setup S cost Ksat e A rate,dec,full_eventual A pos rate sub Ksat e setup S cost ⟨B,j,fun _=>le_rfl⟩ gs poly⟩

theorem hard_histories (G:ExactWidth.PolynomialCircuits):
    ∃L:Language,NE L ∧ ∃p:WilliamsHierarchy.Program,∃A:ℕ,∃h:0<A,
    (∀x:Word,p.acceptsWithin (CircuitLanguages.Fields.word x) (2^(A*(x.length+1)))↔L (CircuitLanguages.Fields.word x)) ∧
    ¬PolyWitnesses p A h:=by
  obtain ⟨L,ne,lower⟩:=nondeterministic_time_hierarchy;obtain ⟨a,p,dec⟩:=ne
  have good (x:Word):p.acceptsWithin (CircuitLanguages.Fields.word x) (2^((a+1)*(x.length+1)))↔L (CircuitLanguages.Fields.word x):=by
    apply largerClock p L (fun n=>2^(a*(n+1))) dec
    exact Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_right _ (Nat.le_succ _))
  refine ⟨L,⟨a,p,dec⟩,p,a+1,Nat.succ_pos _,good,?_⟩
  exact fun easy=>lower (poly_transfer G p (a+1) (Nat.succ_pos _) L good easy)
end Paper7.WilliamsCertificate
#print axioms Paper7.WilliamsCertificate.hard_histories

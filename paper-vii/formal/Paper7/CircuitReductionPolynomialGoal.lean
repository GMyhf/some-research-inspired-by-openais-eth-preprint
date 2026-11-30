import Paper7.CircuitReductionWidthPower
import Paper7.CircuitLanguageExplicitCounts

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
open CircuitEncoding ReductionLanguages WordSimulation.MultiTape

def PolynomialCircuits:Prop:=
  ∀k:ℕ,∃D:Decider,∃K d:ℕ,∃f:ℕ→ℕ,Sublinear f ∧ ∀(w:ℕ) (C:Circuit (Fin w)),
    let x:=Fields.word (Code.write C)
    x.1≤w^k→Decision D x (∃y:Fin w→Bool,C.eval y=true) (K*(x.1+1)^d*2^(f w))

theorem all_polynomial (h:RawCircuits):PolynomialCircuits:=by
  obtain ⟨D,K,d,f,small,solver⟩:=h
  exact fun _=>⟨D,K,d,f,small,fun w C _=>solver w C⟩

theorem listed_sat:∃L:Language,NP L ∧ ∀(w:ℕ) (c:Circuit (Fin w)),
    L (Fields.word (ExplicitFile.word c))↔∃s:Fin w→Bool,c.eval s=true:=by
  obtain ⟨V,checker⟩:=ExplicitFile.fixed_verifier false
  let L:Language:=fun x=>∃y:Fin (x.1+1)→Bool,Accepts V.decider (pair x y)
  refine ⟨L,⟨V,1,1,by intro x;rw [show 1*(x.1+1)^1=x.1+1 by simp]⟩,?_⟩
  intro w c
  change (∃y:Fin ((ExplicitFile.word c).length+1)→Bool,Accepts V.decider (pair (Fields.word (ExplicitFile.word c)) y))↔_
  rw [checker]
  let e:=ExplicitFile.assignmentEquiv c _ ((ExplicitFile.pinned c).trans (Nat.le_succ _))
  constructor
  · rintro ⟨s,ok⟩;exact ⟨(e.symm ⟨s,ok⟩).val,(e.symm ⟨s,ok⟩).property⟩
  · rintro ⟨s,ok⟩;exact ⟨(e ⟨s,ok⟩).val,(e ⟨s,ok⟩).property⟩

theorem strong_polynomial (strong:StrongNP):PolynomialCircuits:=by
  obtain ⟨L,member,accepted⟩:=listed_sat
  obtain ⟨A,d,prep⟩:=OrdinaryFile.normalized
  intro k
  have bound:PolyBound (fun w=>A*(w^k+1)^d):=by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨B,u,cap⟩:=bound
  obtain ⟨D,K,solve⟩:=WidthPower.bounded_machine L (strong L member) B u
  let R:=OrdinaryFile.normalize;let a:=OrdinaryFile.result
  refine ⟨call R a D,A+1+K,d,WidthPower.ticks B,WidthPower.sublinear _,?_⟩
  intro w c
  let x:=Fields.word (Code.write c);let S:=x.1;let y:=OrdinaryFile.listed c;let u':=(OrdinaryFile.named c).length;let cost:=(S+1)^d;let rate:=2^(WidthPower.ticks B w)
  dsimp only
  intro size
  have small:S≤w^k:=size
  obtain ⟨base,ybound⟩:=prep c
  have window:y.1≤B*(w+1)^u:=ybound.trans ((Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right small 1) d)).trans (cap w))
  have meaning:L y↔∃z:Fin w→Bool,c.eval z=true:=(accepted u' (OrdinaryFile.compressed c)).trans (OrdinaryFile.decision c).symm
  obtain ⟨t,clock,answer⟩:=through base (solve w y window) meaning
  refine ⟨t,?_,answer⟩
  have n:1≤cost:=Nat.one_le_pow _ _ (by dsimp [S];omega)
  have h:1≤rate:=Nat.one_le_two_pow
  have p:A*cost+1≤(A+1)*cost:=by rw [Nat.add_mul,Nat.one_mul];omega
  have t1:A*cost+1≤((A+1)*cost)*rate:=p.trans (Nat.le_mul_of_pos_right _ h)
  have t2:K*rate≤(K*cost)*rate:=Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ n)
  change t≤(A+1+K)*cost*rate
  change t≤A*cost+1+K*rate at clock
  rw [Nat.add_mul,Nat.add_mul];exact clock.trans (Nat.add_le_add t1 t2)

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.strong_polynomial


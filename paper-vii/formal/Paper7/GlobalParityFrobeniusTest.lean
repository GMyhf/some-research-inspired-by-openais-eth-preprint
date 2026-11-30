import Paper7.GlobalParityMonicDensity
import Mathlib.RingTheory.PrincipalIdealDomain

/-! The original polynomial-time irreducibility test. An irreducible
polynomial divides X^(2^d)-X precisely when its degree divides d. -/
noncomputable section
namespace Paper7.GlobalParityExactDegree
open Polynomial
def frobeniusTest (d:ℕ):Polynomial F:=X^(2^d)-X
theorem frobenius_factor {p:Polynomial F} (hp:Irreducible p) (d:ℕ):
    p∣frobeniusTest d ↔ p.natDegree∣d:=by
  letI :Fact (Irreducible p):=⟨hp⟩
  let A:=AdjoinRoot p
  let basis:=AdjoinRoot.powerBasisAux hp.ne_zero
  letI :Finite A:=Finite.of_injective basis.equivFun basis.equivFun.injective
  let phi:=FiniteField.frobeniusAlgHom F A
  have dim:Module.finrank F A=p.natDegree:=finrank_quotient_span_eq_natDegree
  have ord:orderOf phi=p.natDegree:=(FiniteField.orderOf_frobeniusAlgHom F A).trans dim
  rw [←ord,orderOf_dvd_iff_pow_eq_one]
  have value:(phi^d) (AdjoinRoot.root p)=(AdjoinRoot.root p)^(2^d):=by
    change (⇑((FiniteField.frobeniusAlgHom F A)^d)) _=_
    rw [AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate,ZMod.card]
  rw [←AdjoinRoot.mk_eq_zero]
  simp only [frobeniusTest,map_sub,map_pow,AdjoinRoot.mk_X,sub_eq_zero]
  constructor
  · intro h;apply AdjoinRoot.algHom_ext;rw [value,h];rfl
  · intro h;rw [←value,h];rfl
theorem coprime_criterion {p:Polynomial F} (mon:p.Monic) (deg:0<p.natDegree):
    Irreducible p ↔ ∀d,0<d→d≤p.natDegree/2→IsCoprime p (frobeniusTest d):=by
  constructor
  · intro hp d pos short
    apply hp.coprime_iff_not_dvd.mpr
    intro bad
    have h:=Nat.le_of_dvd pos ((frobenius_factor hp d).mp bad)
    omega
  · intro tests
    have ne:p≠1:=by intro eq;rw [eq,natDegree_one] at deg;omega
    apply (mon.irreducible_iff_lt_natDegree_lt ne).2
    intro f mono bounds factor
    rw [Finset.mem_Ioc] at bounds
    have nonunit:¬IsUnit f:=fun hu=>bounds.1.ne' (natDegree_eq_zero_of_isUnit hu)
    obtain ⟨q,hi,div_⟩:=WfDvdMonoid.exists_irreducible_factor nonunit mono.ne_zero
    have small:=natDegree_le_of_dvd div_ mono.ne_zero
    have cop:=tests q.natDegree hi.natDegree_pos (small.trans bounds.2)
    exact hi.not_isUnit (cop.isUnit_of_dvd' (div_.trans factor) ((frobenius_factor hi _).2 dvd_rfl))
#print axioms frobenius_factor
#print axioms coprime_criterion
end Paper7.GlobalParityExactDegree
end

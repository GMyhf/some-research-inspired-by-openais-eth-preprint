import Paper7.FinitePrecisionPartialSlots
import Paper7.FinitePrecisionJetCircuit

/-! Actual charged binary inversion in the quotient retaining at most
one variable from each slot. The target may have arbitrary degrees. -/

namespace Paper7.PartialSlots

open Finset MvPolynomial SharedCircuit DivisionElimination
open scoped BigOperators

variable {I J F:Type} [Fintype I] [Fintype J] [DecidableEq J] [Field F]

theorem inverse_coeff (slot:I→J) (U V H:MvPolynomial I F)
    (agree:∀α,Partial slot α→coeff α U=coeff α (H*V)) (unit:eval (fun _=>0) V≠0) :
    let c:=(eval (fun _=>0) V)⁻¹
    let r:=1-C c*V
    ∀α,Partial slot α→coeff α (C c*U*∑j∈range (Fintype.card J+1),r^j)=coeff α H := by
  classical
  intro c r α ha
  let M:=Fintype.card J
  let S:=∑j∈range (M+1),r^j
  have Hr : coeff 0 r=0 := by
    rw [←constantCoeff_eq,←eval_zero]
    simp only [r,c,map_sub,map_mul,map_one,eval_C]
    change 1-((eval (fun _=>0) V)⁻¹*(eval (fun _=>0) V))=0
    rw [inv_mul_cancel₀ unit,sub_self]
  have van (β) (hb:Partial slot β) : coeff β (r^(M+1))=coeff β (0:MvPolynomial I F) := by
    rw [coeff_zero]
    exact positive_power _ Hr _ _ (Nat.lt_succ_of_le (degree_le slot hb))
  have err := polynomial_mul slot (r^(M+1)) 0 H van α ha
  rw [zero_mul,coeff_zero,mul_comm] at err
  have factor : (H*V)*(C c*S)=H-H*r^(M+1) := by
    calc
      _=H*(S*(1-r)) := by dsimp only [r];ring
      _=_ := by rw [show S*(1-r)=1-r^(M+1) from DegreeComponent.geometric_identity _ _];ring
  change coeff α (C c*U*S)=_
  rw [show C c*U*S=U*(C c*S) by ring,polynomial_mul slot U (H*V) _ agree α ha,
    factor,coeff_sub,err,sub_zero]

omit [Fintype I] in
private theorem at_zero (A:MvPolynomial I F) : DegreeComponent.translate (fun _=>0) A=A := by
  have eq:DegreeComponent.translate (fun _:I=>(0:F))=RingHom.id _ := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [DegreeComponent.translate]
  exact DFunLike.congr_fun eq A

theorem compiled_inverse (slot:I→J) {m:ℕ} (P:Program (ArithGate I F) m) (u v:Fin m)
    (H:MvPolynomial I F) (agree:∀α,Partial slot α→coeff α (P.formal.values X u)=coeff α (H*P.formal.values X v))
    (unit:eval (fun _=>0) (P.formal.values X v)≠0) :
    ∃Q:Output I F,Q.length≤3*m+7+5*(Fintype.card J+1).size ∧
      ∀α,Partial slot α→coeff α (Q.body.formal.values X Q.port)=coeff α H := by
  let c:=(eval (fun _=>0) (P.formal.values X v))⁻¹
  refine ⟨componentCircuit (fun _=>0) P u v c (Fintype.card J),component_cost ..,?_⟩
  rw [component_polynomial,at_zero,at_zero]
  exact inverse_coeff slot _ _ H agree unit

section Trace

variable {R:Type} [CommRing R] [IsDomain R] [IsLocalRing R]

def point (π c:R) (b:ℕ) (mask:I→Bool) (i:I) := if mask i then π^b*c else 0

/-- The input is one actual unit-rational trace on the full sparse test
set. Bits of coefficient representatives do not occur among its gates. -/
theorem realized (slot:I→J) (π c:R) (hπ0:π≠0) (hπ:IsLocalRing.residue R π=0) (hc:IsUnit c)
    (b p:ℕ) (hb:0<b) (hp:b*Fintype.card J+1≤p)
    (t:RationalCircuit.Trace I R) (H:MvPolynomial I R)
    (works:∀mask:I→Bool,Allowed slot mask→let x:=point π c b mask
      UnitCircuit.run (RadixGrid.finiteProjection π p) t x=
        some (RadixGrid.finiteProjection π p (eval x H))) :
    ∃Q:Output I (IsLocalRing.ResidueField R),Q.length≤12*t.length+10+5*(Fintype.card J+1).size ∧
      ∀α,Partial slot α→coeff α (Q.body.formal.values X Q.port)=IsLocalRing.residue R (coeff α H) := by
  classical
  let f:=RadixGrid.finiteProjection π p
  let res:=IsLocalRing.residue R
  let V:=UnitCircuit.den t
  let U:=UnitCircuit.num t
  have tests (mask:I→Bool) (hm:Allowed slot mask) :
      π^p∣eval (point π c b mask) U-eval (point π c b mask) (H*V) := by
    have hv:=(UnitCircuit.run_polynomials f t (point π c b mask) _ (works mask hm)).2
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change f (_-_) = 0
    simpa only [map_sub,map_mul,sub_eq_zero] using hv
  have cof (α) (h:Partial slot α) : res (coeff α U)=res (coeff α (H*V)) := by
    obtain ⟨z,hz⟩:=coefficient slot π c hπ0 hc b p hb hp U (H*V) tests α h
    apply sub_eq_zero.mp
    rw [←map_sub,hz,map_mul,show res π=0 from hπ,zero_mul]
  have rz (mask:I→Bool) (hm:Allowed slot mask) :=
    (UnitCircuit.run_polynomials f t (point π c b mask) _ (works mask hm)).1
  let m:I→Bool:=fun _=>false
  have no:Allowed slot m:=by intro j;simp [m]
  have eu : IsUnit (f (eval (fun _:I=>0) V)) := by simpa only [point,m,Bool.false_eq_true,if_false,V] using rz m no
  have ideal_le:Ideal.span ({π^p}:Set R)≤IsLocalRing.maximalIdeal R := by
    rw [Ideal.span_singleton_le_iff_mem]
    apply (IsLocalRing.residue_eq_zero_iff _).mp
    rw [map_pow,hπ,zero_pow (show p≠0 by omega)]
  have er : IsUnit (res (eval (fun _:I=>0) V)) := by
    simpa only [f,RadixGrid.finiteProjection,res,IsLocalRing.residue_def,Ideal.Quotient.factor_mk] using eu.map (Ideal.Quotient.factor ideal_le)
  have align : eval (fun _:I=>(0:IsLocalRing.ResidueField R)) (MvPolynomial.map res V)=res (eval (fun _:I=>(0:R)) V) := by
    have e : res ∘ (fun _:I=>(0:R))=fun _=>0:=funext fun _=>map_zero res
    rw [eval_map,eval₂_comp,e]
  let Cc:=UnitCircuit.compile t.program
  let P:=Cc.body.mapConstants res
  let u:=Cc.numerator t.output
  let v:=Cc.denominator t.output
  have hu:P.formal.values X u=MvPolynomial.map res U:=ScalarExtensionCompilation.formal_map res Cc.body u
  have hv:P.formal.values X v=MvPolynomial.map res V:=ScalarExtensionCompilation.formal_map res Cc.body v
  obtain ⟨Q,cost,correct⟩:=compiled_inverse slot P u v (MvPolynomial.map res H)
    (fun α h=>by rw [hu,hv,←map_mul,coeff_map,coeff_map];exact cof α h)
    (by rw [hv,align];exact er.ne_zero)
  have ce:=UnitCircuit.compile_cost t.program
  refine ⟨Q,by dsimp only [Cc,P] at cost;omega,?_⟩
  simpa only [coeff_map] using correct

#print axioms inverse_coeff
#print axioms compiled_inverse
#print axioms realized

end Trace
end Paper7.PartialSlots

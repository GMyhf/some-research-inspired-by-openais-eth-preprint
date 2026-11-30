import Paper7.AlgebraPermissionFixedInterpreter

/-! A gate's true branch in the bounded decoder. All gate and data
addresses have exactly the compact numbering of the original fixed
interpreter, with reverse predecessor indexing at each prefix. -/
namespace Paper7.PermissionFixedGateChoice
open SharedCircuit UniversalCodec
open scoped Classical
def choice (s k:ℕ) (flag:ℕ→Bool) (x:Fin s→Bool) (r:Fin k→Bool):Prop:=
  flag 1=true ∨ (∃j:Fin s,flag (2+j.val)=true ∧ x j=true) ∨
    ∃i j:Fin k,flag (2+s+i.val*s+j.val)=true ∧ ¬(r i=true ∧ r j=true)
theorem semantic {s k:ℕ} (flag:ℕ→Bool) (x:Fin s→Bool) (r:Fin k→Bool):
    choice s k flag x r↔∃g:Code s k,flag (number g)=true ∧ (gate g).interpret x r=true:=by
  constructor
  · rintro (b|⟨j,yes,val⟩|⟨i,j,yes,no⟩)
    · exact ⟨.inl true,b,rfl⟩
    · exact ⟨.inr (.inl j),yes,val⟩
    · exact ⟨.inr (.inr (i,j)),yes,by change (!(r i && r j))=true;cases ei:r i <;> cases ej:r j <;> simp_all⟩
  · rintro ⟨(b|j|⟨i,j⟩),yes,val⟩
    · cases b
      · exact Bool.noConfusion val
      · exact Or.inl yes
    · exact Or.inr (Or.inl ⟨j,yes,val⟩)
    · refine Or.inr (Or.inr ⟨i,j,yes,?_⟩);change (!(r i && r j))=true at val;cases ei:r i <;> cases ej:r j <;> simp_all
theorem gate_ {s k:ℕ} (g:BoolGate (Fin s) k) (hk:k≤s) (flag:ℕ→Bool)
    (match_:∀c:Code s k,flag (number c)=decide (number (ofGate g)=number c))
    (x:Fin s→Bool) (r:Fin k→Bool):
    choice s k flag x r↔g.interpret x r=true:=by
  rw [semantic];constructor
  · rintro ⟨c,sel,good⟩
    rw [match_,decide_eq_true_eq] at sel
    have eq:=number_injective hk sel;subst c;simpa only [gate_inverse] using good
  · intro good;refine ⟨ofGate g,?_,?_⟩
    · rw [match_];exact decide_eq_true rfl
    · simpa only [gate_inverse] using good

#print axioms gate_
end Paper7.PermissionFixedGateChoice

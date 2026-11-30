import Paper7.AlgebraPermissionUniversalAuxCNF
import Paper7.FinitePrecisionExposedOrdinary

/-! Final padding is an actual ordinary formula, one fresh variable and
one negative singleton per physical signed unit. Its assignment restriction
is a bijection even when the old formula has no satisfying assignment. -/
namespace Paper7.PermissionUniversalLiteralPadding
open DefinitionalCNF CNFCloning SourceFormula NativeNetwork
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} (F:CNF V) (U:Type) [Fintype U]

noncomputable def forced:CNF (V⊕U):=List.ofFn (fun i:Fin (Fintype.card U)=>[(Sum.inr ((Fintype.equivFin U).symm i),false)])
noncomputable def finalFormula:CNF (V⊕U):=rename Sum.inl F++forced (V:=V) U

theorem forced_iff (z:V⊕U→Bool):Holds (forced (V:=V) U) z ↔ ∀u,z (.inr u)=false:=by
  constructor
  · intro h u
    have hit:[(Sum.inr u,false)]∈forced (V:=V) U:=List.mem_ofFn.mpr ⟨Fintype.equivFin U u,by rw [Equiv.symm_apply_apply]⟩
    have at_:=h _ hit
    cases eq:z (.inr u) <;> simp_all [clauseValue,literalValue]
  · intro h C mem;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp mem;simp [clauseValue,literalValue,h]

theorem holds (z:V⊕U→Bool):Holds (finalFormula F U) z ↔ Holds F (z∘Sum.inl) ∧ ∀u,z (.inr u)=false:=by
  rw [finalFormula,holds_append,holds_rename,forced_iff]

noncomputable def models:{z:V⊕U→Bool // Holds (finalFormula F U) z}≃{x:V→Bool // Holds F x} where
  toFun z:=⟨z.val∘Sum.inl,((holds F U z.val).mp z.property).1⟩
  invFun x:=⟨Sum.elim x.val (fun _=>false),(holds F U _).mpr ⟨x.property,fun _=>rfl⟩⟩
  left_inv z:=by apply Subtype.ext;funext j;cases j with
                 | inl v=>rfl
                 | inr u=>exact (((holds F U z.val).mp z.property).2 u).symm
  right_inv _:=rfl

theorem width (small:∀C∈F,C.length≤3):∀C∈finalFormula F U,C.length≤3:=by
  intro C mem;rcases List.mem_append.mp mem with h|h
  · rcases List.mem_map.mp h with ⟨D,hd,rfl⟩;simpa using small _ hd
  · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h;exact Nat.le_of_lt (by decide:1<3)

theorem sizes [Fintype V]:(finalFormula F U).length=F.length+Fintype.card U ∧
    Fintype.card (V⊕U)+(finalFormula F U).length=Fintype.card V+F.length+2*Fintype.card U:=by
  simp [finalFormula,forced,rename];omega

theorem hard [Fintype V] (R:Type) [CommRing R]:
    contraction (ExposedOrdinary.network (sideOwner F) (physicalTable F (fun _ _=>(1:R))) (fun _:U=>false))=
      (Fintype.card {z:V⊕U→Bool // Holds (finalFormula F U) z}:R):=by
  rw [ExposedOrdinary.original]
  change SourceHost.original (sideOwner F) _=_
  rw [tensor_value,CNFPortNetwork.models_sum,Fintype.card_congr (models F U)];simp

#print axioms models
#print axioms sizes
#print axioms hard
end Paper7.PermissionUniversalLiteralPadding

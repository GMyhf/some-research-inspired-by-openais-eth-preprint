import Paper7.WordMemoryBoundedRelation

/-! Exact parsimonious counting for an arbitrary actual Boolean block,
including shared gates, signed wires, and a prescribed output bit. -/
namespace Paper7.WordSimulation.GateClauses
open DefinitionalCNF

def acceptedEquiv {I O : Type} (c : Block I O) (o : O) :
    {z : I⊕Aux c→Bool // Holds (accepted c o) z} ≃ {x : I→Bool // c.run x o=true} where
  toFun z:=⟨z.val ∘ Sum.inl,by
    have same : Sum.elim (z.val ∘ Sum.inl) (z.val ∘ Sum.inr)=z.val:=by funext i;cases i <;> rfl
    exact ((accepted_iff c o _ _).mp (same ▸ z.property)).2⟩
  invFun x:=⟨Sum.elim x.val (gateValues c x.val),(accepted_iff c o _ _).mpr ⟨rfl,x.property⟩⟩
  left_inv z:=by
    apply Subtype.ext
    have same : Sum.elim (z.val ∘ Sum.inl) (z.val ∘ Sum.inr)=z.val:=by funext i;cases i <;> rfl
    have aux:=((accepted_iff c o _ _).mp (same ▸ z.property)).1
    funext i
    cases i with
    | inl j=>rfl
    | inr j=>exact (congrFun aux j).symm
  right_inv _:=rfl

def acceptedNumbers (c : Block (Fin n) O) : (Fin n⊕Aux c) ≃ Fin (n+c.gates):=
  ((Equiv.refl _).sumCongr (numbered c)).trans finSumFinEquiv

def acceptedFile (c : Block (Fin n) O) (o : O) : CNF (Fin (n+c.gates)):=
  rename (acceptedNumbers c) (accepted c o)

def renamedAcceptedEquiv (c : Block (Fin n) O) (o : O) :
    {z : Fin (n+c.gates)→Bool // Holds (acceptedFile c o) z} ≃
      {z : (Fin n⊕Aux c)→Bool // Holds (accepted c o) z} where
  toFun z:=⟨z.val ∘ acceptedNumbers c,(holds_rename ..).mp z.property⟩
  invFun z:=⟨z.val ∘ (acceptedNumbers c).symm,(holds_rename ..).mpr (by
    simpa only [Function.comp_def,Equiv.symm_apply_apply] using z.property)⟩
  left_inv z:=by
    apply Subtype.ext
    funext i
    exact congrArg z.val ((acceptedNumbers c).apply_symm_apply i)
  right_inv z:=by
    apply Subtype.ext
    funext i
    exact congrArg z.val ((acceptedNumbers c).symm_apply_apply i)

def acceptedFileEquiv (c : Block (Fin n) O) (o : O) :
    {z : Fin (n+c.gates)→Bool // Holds (acceptedFile c o) z} ≃ {x : Fin n→Bool // c.run x o=true} :=
  (renamedAcceptedEquiv c o).trans (acceptedEquiv c o)

theorem accepted_file_count (c : Block (Fin n) O) (o : O) :
    Nat.card {z : Fin (n+c.gates)→Bool // Holds (acceptedFile c o) z}=Nat.card {x : Fin n→Bool // c.run x o=true}:=
  Nat.card_congr (acceptedFileEquiv c o)

theorem accepted_file_size (c : Block (Fin n) O) (o : O) :
    (acceptedFile c o).length≤4*c.gates+1 ∧ ∀d∈acceptedFile c o,d.length≤3 := by
  constructor
  · simpa only [acceptedFile,rename,List.length_map] using (accepted_size c o).1
  · intro d hd
    obtain ⟨c',hc,rfl⟩:=List.mem_map.mp hd
    simpa only [List.length_map] using (accepted_size c o).2 c' hc

#print axioms accepted_file_count
end Paper7.WordSimulation.GateClauses

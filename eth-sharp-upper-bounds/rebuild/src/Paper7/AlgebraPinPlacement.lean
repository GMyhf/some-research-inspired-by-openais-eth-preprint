import Paper7.AlgebraPinOwners
import Paper7.AlgebraCompleteRoot

/-! The unique signed permission unit is an actual indexed literal on
the common width-three graph and a distinct positive-side subdivision
wire. An arbitrary certified Appendix D cut accounts for these
particular physical owners in its per-group port capacity. -/

namespace Paper7.PinOwners
open DefinitionalCNF OrdinaryPermissions FixedClause NativeNetwork CNFCloning SourceFormula
open scoped Classical BigOperators

variable {V I:Type} [Fintype I] [Fintype V]

omit [Fintype I] [Fintype V] in
theorem unary_length (c:Clause (V⊕I)) (i:I) (h:unary c=some i) : c.length=1 := by
  cases c with
  | nil=>cases h
  | cons l t=>cases t with
              | nil=>rfl
              | cons l' t'=>rcases l with ⟨v,b⟩;cases v <;> cases h

variable (F:CNF V) (q:I→V) (w s:I→Bool)
variable (z:Signs (add F q w s))

noncomputable def oldClause (c:Fin (add F q w s).length) : Fin (graph (add F q w s) z).length :=
  ⟨c.val,by simp [FixedClause.graph,sourceAt];omega⟩

theorem old_length (c:Fin (add F q w s).length) : (graph (add F q w s) z)[oldClause F q w s z c].length=(add F q w s)[c].length := by
  change ((graph (add F q w s) z)[c.val]'(oldClause F q w s z c).isLt).length=_
  unfold FixedClause.graph
  rw [List.getElem_append_left (by simp [sourceAt])]
  simp [sourceAt]

noncomputable def original_pin : I ↪ Position (graph (add F q w s) z) where
  toFun i:=
    let c:=pin F q w s i
    ⟨oldClause F q w s z c,⟨0,by rw [old_length];change 0<((add F q w s).get c).length;rw [unary_length _ i ((located F q w s i c).mpr rfl)];decide⟩⟩
  inj' :=by
    intro i j h;apply (pin F q w s).injective;apply Fin.ext
    exact congrArg (fun x:Position (graph (add F q w s) z)=>x.1.val) h

noncomputable def realWire : I ↪ (Position (graph (add F q w s) z)×Bool) :=
  (original_pin F q w s z).trans ⟨fun p=>(p,true),fun _ _ h=>congrArg Prod.fst h⟩

theorem real_owner (i:I) : sideOwner (graph (add F q w s) z) (realWire F q w s z i)=
    Sum.inr (oldClause F q w s z (pin F q w s i)) := rfl

variable {R:Type} [CommRing R] {a B d:ℕ} (M:Net R) (P:Packing M a B) (O:Ownership P d 64) (pad:Padding P O)
  (embed:I ↪ M.E)

omit [CommRing R] in
include pad in
theorem group_cap (g:Fin 64) :
    64*Fintype.card {i:I //O.rg (M.left (embed i))=g}≤3*Fintype.card M.E := by
  let h:{i:I //O.rg (M.left (embed i))=g} ↪ PersistedPorts.RowFiber P O g :=
    ⟨fun i=>⟨⟨M.left (embed i.val),i.property⟩,⟨embed i.val,rfl⟩⟩,fun x y e=>
      Subtype.ext (embed.injective (congrArg (fun p:PersistedPorts.RowFiber P O g=>p.2.val) e))⟩
  let e:ChildRows P O g≃PersistedPorts.RowFiber P O g:=Equiv.ofBijective _ (PersistedPorts.row_bijective P O g)
  have z:=Fintype.card_le_of_embedding ((h.trans e.symm.toEmbedding).trans (pad.row g))
  rw [Fintype.card_fin] at z
  exact (Nat.mul_le_mul_left 64 z).trans pad.padded

#print axioms original_pin
#print axioms realWire
#print axioms real_owner
#print axioms group_cap
end Paper7.PinOwners

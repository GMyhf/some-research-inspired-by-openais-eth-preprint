import Paper7.PermissionFixedBinaryRows

/-! One signed unit pins each public primary bit. A satisfying total
assignment consists of exactly the original witness and the uniquely
computed gate values, including when there are no witness slots. -/
namespace Paper7.PermissionFixedPrefixPins
open DefinitionalCNF SharedCircuit CircuitEncoding
variable {t w N:ℕ} (c:Circuit (Fin N)) (e:Fin (t+w)≃Fin N) (p:Fin t→Bool)
def pins:CNF (Wire (Fin N) c.gates):=List.ofFn (fun i:Fin t=>[(Sum.inl (e (Fin.castAdd w i)),p i)])
def core:=CircuitEncoding.formula c++pins c e p
def assignment (y:Fin w→Bool):Fin N→Bool:=(Fin.append p y)∘e.symm
def witness (z:Wire (Fin N) c.gates→Bool):Fin w→Bool:=fun j=>z (.inl (e (Fin.natAdd t j)))
def full (y:Fin w→Bool):Wire (Fin N) c.gates→Bool:=Sum.elim (assignment e p y) (c.table.run (Op.value (assignment e p y)))
theorem constrained (z:Wire (Fin N) c.gates→Bool):Holds (pins c e p) z ↔ ∀i,z (.inl (e (Fin.castAdd w i)))=p i:=by
  have single (j:Fin t):clauseValue z [(Sum.inl (e (Fin.castAdd w j)),p j)]=true ↔ z (.inl (e (Fin.castAdd w j)))=p j:=by
    cases p j <;> simp [clauseValue,literalValue]
  constructor
  · intro h i;exact (single i).mp (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · rintro h C hC;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hC;exact (single i).mpr (h i)
theorem recovered (z:Wire (Fin N) c.gates→Bool) (h:Holds (core c e p) z):
    z=full c e p (witness c e z) ∧ c.eval (assignment e p (witness c e z))=true:=by
  obtain ⟨m,b⟩:=(holds_append ..).mp h
  have pinned:=(constrained c e p z).mp b
  have a:assignment e p (witness c e z)=z∘Sum.inl:=by
    funext j;obtain ⟨i,rfl⟩:=e.surjective j
    unfold assignment;rw [Function.comp_apply,Equiv.symm_apply_apply]
    refine Fin.addCases (fun l=>?_) (fun l=>?_) i
    · exact (Fin.append_left _ _ _).trans (pinned l).symm
    · exact Fin.append_right _ _ _
  have split_:Sum.elim (z∘Sum.inl) (z∘Sum.inr)=z:=by funext j;cases j <;> rfl
  obtain ⟨gates_,yes⟩:=(satisfies c (z∘Sum.inl) (z∘Sum.inr)).mp (split_ ▸ m)
  rw [a];refine ⟨?_,yes⟩
  unfold full;rw [a,←gates_,split_]
theorem filled (y:Fin w→Bool) (h:c.eval (assignment e p y)=true):Holds (core c e p) (full c e p y):=by
  apply (holds_append ..).mpr;refine ⟨(satisfies c _ _).mpr ⟨rfl,h⟩,(constrained ..).mpr ?_⟩
  intro i;change Fin.append p y (e.symm (e (Fin.castAdd w i)))=p i
  rw [Equiv.symm_apply_apply,Fin.append_left]
def models:{z:Wire (Fin N) c.gates→Bool//Holds (core c e p) z}≃{y:Fin w→Bool//c.eval (assignment e p y)=true} where
  toFun z:=⟨witness c e z.val,(recovered c e p z.val z.property).2⟩
  invFun y:=⟨full c e p y.val,filled c e p y.val y.property⟩
  left_inv z:=Subtype.ext (recovered c e p z.val z.property).1.symm
  right_inv y:=by apply Subtype.ext;funext j
                  change Fin.append p y.val (e.symm (e (Fin.natAdd t j)))=y.val j
                  rw [Equiv.symm_apply_apply,Fin.append_right]

#print axioms models
end Paper7.PermissionFixedPrefixPins

import Paper7.AlgebraPinPlacement

/-! Literal-level locality survives occurrence cloning.  The statements
read the actual ordered clause lists, including all constant implications. -/
namespace Paper7.ClonedSignLocal
open DefinitionalCNF CNFCloning FixedClause OrdinaryPermissions
open scoped Classical

variable {V : Type} [Fintype V] (F : CNF V)

def signAt {A : Type} (T : CNF A) (c j : ℕ) : Option Bool :=
  (T[c]?).bind (fun l => (l[j]?).map Prod.snd)

omit [Fintype V] in
theorem repaint_read (s : Signs F) (p : Position F) :
    signAt (repaint F s) p.1.val p.2.val = some (s p) := by
  simp [signAt,repaint,p.1.isLt]

omit [Fintype V] in
theorem from_repaint (s : Signs F) (T : CNF V) (h : repaint F s=T) (p : Position F) :
    some (s p)=signAt T p.1.val p.2.val := by
  rw [←h,repaint_read]

theorem graph_read (s : Signs F) (c j : ℕ) :
    signAt (graph F s) c j =
      if hc : c<F.length then
        if hj : j<(F[c]'hc).length then some (s ⟨⟨c,hc⟩,⟨j,hj⟩⟩) else none
      else signAt (OccurrenceCycle.implications F) (c-F.length) j := by
  by_cases hc : c<F.length
  · simp [signAt,graph,sourceAt,List.getElem?_append,hc]
  · simp [signAt,graph,sourceAt,List.getElem?_append,hc]

noncomputable def oldClause (base : Signs F) (c : Fin F.length) : Fin (graph F base).length :=
  ⟨c.val,by simp [graph,sourceAt];omega⟩

theorem owned_equal (base s z : Signs F) (u v : Signs (graph F base))
    (hu : repaint (graph F base) u=graph F s) (hv : repaint (graph F base) v=graph F z)
    {J : Type} (O : Fin (graph F base).length → J) (g : J)
    (same : ∀ p : Position F, O (oldClause F base p.1)=g → s p=z p)
    (p : Position (graph F base)) (owned : O p.1=g) : u p=v p := by
  apply Option.some.inj
  rw [from_repaint (graph F base) u _ hu p,from_repaint (graph F base) v _ hv p,
    graph_read,graph_read]
  split
  · next hc =>
    split
    · next hj =>
      congr 1
      apply same ⟨⟨p.1.val,hc⟩,⟨p.2.val,hj⟩⟩
      exact owned
    · rfl
  · rfl

#print axioms owned_equal
#print axioms repaint_read
#print axioms from_repaint
#print axioms graph_read
end Paper7.ClonedSignLocal

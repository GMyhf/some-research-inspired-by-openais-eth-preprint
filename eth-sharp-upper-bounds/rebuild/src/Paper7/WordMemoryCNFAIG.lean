import Paper7.WordMemoryCNFGates

/-! The signed input wires and every declaration of a Lean standard-library
AND-inverter graph are encoded directly. A well-founded induction recovers
the unique value of each named gate, including unused declarations. -/
namespace Paper7.WordSimulation.GateClauses
open DefinitionalCNF
open Std.Sat (AIG)

variable {α X : Type} [DecidableEq α] [Hashable α]

def aigRow (g : AIG α) (inputs : α → Ref X) (name : Fin g.decls.size → X) (i : Fin g.decls.size) :
    CNF X :=
  match h : g.decls[i.val] with
  | .false => constant (name i) false
  | .atom a => copy (name i) (inputs a)
  | .gate l r =>
    have lt := g.hdag i.isLt h
    binary (name i) (· && ·) (signed (name ⟨l.gate,by omega⟩) l.invert)
      (signed (name ⟨r.gate,by omega⟩) r.invert)

def aigCNF (g : AIG α) (inputs : α → Ref X) (name : Fin g.decls.size → X) : CNF X :=
  (List.finRange g.decls.size).flatMap (aigRow g inputs name)

def aigValue (g : AIG α) (input : α → Bool) (i : Fin g.decls.size) :=
  AIG.denote.go i.val g.decls input i.isLt g.hdag

theorem aig_small (g : AIG α) (p : α → Ref X) (f : Fin g.decls.size → X) :
    Small (aigCNF g p f) g.decls.size := by
  have h (i : Fin g.decls.size) : Small (aigRow g p f i) 1 := by
    unfold aigRow
    split
    · apply constant_small
    · apply copy_small
    · apply binary_small
  simpa [aigCNF] using flat_small (List.finRange g.decls.size) (aigRow g p f) h

theorem aig_row_equation (g : AIG α) (p : α → Ref X) (f : Fin g.decls.size → X) (v : X → Bool)
    (i : Fin g.decls.size)
    (earlier : ∀ j : Fin g.decls.size, j.val < i.val → v (f j) = aigValue g (fun a => literalValue v (p a)) j) :
    Holds (aigRow g p f i) v ↔ v (f i) = aigValue g (fun a => literalValue v (p a)) i := by
  unfold aigRow
  unfold aigValue
  rw [AIG.denote.go]
  split
  next h => split <;> first | exact constant_spec v _ _ | grind
  next a h => rw [copy_spec]; split <;> grind
  next l r h =>
    obtain ⟨left,right⟩ := g.hdag i.isLt h
    simp only [binary_spec,signed_value]
    rw [earlier ⟨l.gate,left.trans i.isLt⟩ left,earlier ⟨r.gate,right.trans i.isLt⟩ right]
    split
    · grind
    · grind
    next a b h' =>
      obtain ⟨rfl,rfl⟩ := AIG.Decl.gate.inj (h.symm.trans h')
      rfl

theorem aig_unique (g : AIG α) (p : α → Ref X) (f : Fin g.decls.size → X) (v : X → Bool) :
    Holds (aigCNF g p f) v ↔ ∀ i, v (f i) = aigValue g (fun a => literalValue v (p a)) i := by
  simp only [aigCNF,flat_holds,List.mem_finRange,forall_true_left]
  constructor
  · intro rows
    have go (n : ℕ) : ∀ h : n < g.decls.size, v (f ⟨n,h⟩) = aigValue g (fun a => literalValue v (p a)) ⟨n,h⟩ := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn
        apply (aig_row_equation g p f v ⟨n,hn⟩ (fun j lt => ih j.val lt j.isLt)).mp (rows _)
    exact fun i => go i.val i.isLt
  · intro assigned i
    exact (aig_row_equation g p f v i (fun j _ => assigned j)).mpr (assigned i)

end Paper7.WordSimulation.GateClauses
#print axioms Paper7.WordSimulation.GateClauses.aig_unique

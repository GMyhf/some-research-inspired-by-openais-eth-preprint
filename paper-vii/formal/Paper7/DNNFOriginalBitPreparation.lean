import Paper7.DNNFOriginalBitRouting

/-! All clauses enter as signed source wires. For each original bag, compute
the actual placement flag once per clause and share it over all 2^d rows.
The price includes every searched occurrence, bit comparison, local lookup,
truth-table mask and conjunction. -/
namespace Paper7.DNNF.OrdinaryTree.BitRows
open WordSimulation WordSimulation.Arithmetic DefinitionalCNF OrdinarySource

def masked {I : Type} {a d : ℕ} (keys : Fin d → Name I a) (s : Shape (Name I a)) (i : Site s)
    (l : List (Signed I a)) : Block I (Fin (2^d)) :=
  .seq (.fork (path l s i) (allRows keys [l]))
    (Block.vector _ (fun j => .binary (fun active value => !active || value) (.inl ()) (.inr j)))

theorem masked_run {I : Type} {a d : ℕ} (v : I→Bool) (keys : Fin d → Name I a)
    (s : Shape (Name I a)) (i : Site s) (l : List (Signed I a)) (r : Fin (2^d)) :
    (masked keys s i l).run v r = true ↔
      ((actualTree v s).locate (clauseVars (l.map (actual v))) = siteOf v s i →
        clauseValue (indexedValue v keys r) (l.map (actual v)) = true) := by
  have localTruth := allRows_correct v keys [l] r
  simp only [List.map_cons,List.map_nil,Holds,List.mem_singleton,forall_eq] at localTruth
  have flag := path_correct v l s i
  change (Block.vector _ _).run (Sum.elim ((path l s i).run v) ((allRows keys [l]).run v)) r = true ↔ _
  rw [Block.run_vector]
  change (!(path l s i).run v () || (allRows keys [l]).run v r) = true ↔ _
  rw [←flag,←localTruth]
  cases (path l s i).run v () <;> simp

def prepared {I : Type} {a d : ℕ} (keys : Fin d → Name I a) (s : Shape (Name I a)) (i : Site s) :
    List (List (Signed I a)) → Block I (Fin (2^d))
  | [] => (Block.constant true).project (fun _ => ())
  | l :: ls => .seq (.fork (masked keys s i l) (prepared keys s i ls))
      (Block.vector _ (fun r => .binary (· && ·) (.inl r) (.inr r)))

theorem prepared_correct {I : Type} {a d : ℕ} (v : I→Bool) (keys : Fin d → Name I a)
    (s : Shape (Name I a)) (i : Site s) (f : List (List (Signed I a))) (r : Fin (2^d)) :
    (prepared keys s i f).run v r = true ↔
      ∀ l∈f,(actualTree v s).locate (clauseVars (l.map (actual v))) = siteOf v s i →
        clauseValue (indexedValue v keys r) (l.map (actual v)) = true := by
  induction f with
  | nil => simp [prepared,Block.run]
  | cons l ls ih =>
    change (Block.vector _ _).run (Sum.elim ((masked keys s i l).run v) ((prepared keys s i ls).run v)) r = true ↔ _
    rw [Block.run_vector]
    change ((masked keys s i l).run v r && (prepared keys s i ls).run v r) = true ↔ _
    simp only [Bool.and_eq_true,masked_run,ih,List.mem_cons,forall_eq_or_imp]

def rowPrice (a d : ℕ) := d*(2*a+3)+3
def routePrice (a n : ℕ) := n*(2*a+2)+2

def preparationPrice (a d n h c K : ℕ) :=
  1+3*c+h*(K*routePrice a n+2*c)+2^d*(K*rowPrice a d+5*c)

theorem masked_cost {I : Type} {a d : ℕ} (keys : Fin d → Name I a)
    (s : Shape (Name I a)) (i : Site s) (l : List (Signed I a)) :
    (masked keys s i l).gates ≤
      3+height s*(l.length*routePrice a (occurrences s).length+2) +
        2^d*(l.length*rowPrice a d+4) := by
  have p := path_cost l s i
  simp only [masked,Block.gates,allRows_cost,Block.gates_vector,literals,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero,List.length_cons,List.length_nil]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one]
  simp only [rowPrice,routePrice]
  have factor (n x : ℕ) : n*(x+2*(0+1)+1)+n = n*(x+4) := by ring
  have := factor (2^d) (l.length*(d*(2*a+3)+3))
  omega

theorem prepared_cost {I : Type} {a d : ℕ} (keys : Fin d → Name I a)
    (s : Shape (Name I a)) (i : Site s) (f : List (List (Signed I a))) :
    (prepared keys s i f).gates ≤ preparationPrice a d (occurrences s).length (height s) f.length (literals f) := by
  induction f with
  | nil => simp [prepared,Block.gates,preparationPrice,literals]
  | cons l ls ih =>
    simp only [prepared,Block.gates,Block.gates_vector,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,Nat.mul_one]
    apply le_trans (Nat.add_le_add_right (Nat.add_le_add (masked_cost keys s i l) ih) _)
    rw [List.length_cons,show literals (l::ls) = l.length+literals ls from rfl]
    unfold preparationPrice
    apply le_of_eq
    ring

end Paper7.DNNF.OrdinaryTree.BitRows
#print axioms Paper7.DNNF.OrdinaryTree.BitRows.prepared_correct
#print axioms Paper7.DNNF.OrdinaryTree.BitRows.prepared_cost

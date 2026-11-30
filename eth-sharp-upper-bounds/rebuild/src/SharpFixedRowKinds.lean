import SharpFixedIncidenceBank
namespace SharpETH.Fixed.Incidence

/-- Stored clause positions are indices in the actual filtered global
edge list, not indices in an unordered clause occurrence set. -/
inductive RowKind where
  | signed (lits : List (ℕ × Bool))
  | equal
  deriving DecidableEq

def equalRow (x : List Bool) : Bool := x.all (fun b=>b == x.headD false)

def signedRow (lits : List (ℕ × Bool)) (x : List Bool) : Bool :=
  lits.any (fun l=> x[l.1]? == some l.2)

def rowEval (kind : RowKind) (x : List Bool) : Bool :=
  match kind with
  | .signed lits => signedRow lits x
  | .equal => equalRow x

theorem signed_row_iff (lits : List (ℕ × Bool)) (x : List Bool) :
    rowEval (.signed lits) x=true ↔ ∃ l ∈ lits, x[l.1]? = some l.2 := by
  simp [rowEval,signedRow]

theorem equal_row_iff (x : List Bool) :
    rowEval .equal x=true ↔ ∃ c, ∀ b ∈ x, b=c := by
  simp only [rowEval,equalRow,List.all_eq_true,beq_iff_eq]
  constructor
  · intro h
    exact ⟨x.headD false,h⟩
  · rintro ⟨c,h⟩
    cases x with
    | nil => simp
    | cons a rest =>
      have hc : a=c := h a (List.mem_cons_self ..)
      intro z hz
      simpa [hc] using h z hz

theorem equal_exact_pair (a b : Bool) : rowEval .equal [a,b]=true ↔ a=b := by
  cases a <;> cases b <;> decide

def fixedZero (x : List Bool) : Bool := x == [false]

theorem neutral_exact_pair (a : Bool) : fixedZero [a] = true ↔ a=false := by
  simp [fixedZero]

#print axioms signed_row_iff
#print axioms equal_row_iff
#print axioms equal_exact_pair
#print axioms neutral_exact_pair
end SharpETH.Fixed.Incidence


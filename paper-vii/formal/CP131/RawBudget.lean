import Paper7.CircuitFeedbackOriginalSearch

/-!
An arbitrary-width budget field is unary bit length followed by that many
MSB-first binary digits. Width zero and leading zeroes are legal. The two raw
fields follow the unmodified CP131 circuit file, including its output pointer.
The bounded comparisons below never store the decoded raw integer in a counter.
-/
namespace Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.Emit NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.RankReduction.Physical.GateQueries
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionExposedPublicPowers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open PermissionBareRecordRelation NativeGraphQuery

/-- Each digit width belongs to the input. It need not be minimal. -/
def budgetField (r z : Nat) : List Bool := Fields.unary r ++ Code.field r z

def sourceFile (p : Graph w g) (out : Fin g) (r k s h : Nat) : List Bool :=
  source p out ++ (budgetField r k ++ budgetField s h)

def measuredCost (p : Graph w g) (out : Fin g) (r k s h : Nat) : Nat :=
  w + (sourceFile p out r k s h).length

@[simp] theorem fieldLength (r z : Nat) : (budgetField r z).length = r+1+r := by
  simp [budgetField, ResidueSegments.unary_length, Code.field_length]

theorem chargedLength (p : Graph w g) (out : Fin g) (r k s h : Nat) :
    measuredCost p out r k s h = cost p out + (r+1+r) + (s+1+s) := by
  simp [measuredCost, sourceFile, cost, Nat.add_assoc]

/-- Candidate x is the raw value when below c, or c when no smaller
candidate matches the entire raw field. The bound of the search is c. -/
def clippedRel (base lim a width c x : Term d) : Rel d :=
  .or (exactNat base lim a width x)
    (.and (.pure_ (.eq x c))
      (.not (.ex c (exactNat base.up lim.up a.up width.up index))))

theorem clippedMatch (base lim a width c x : Term d) (v : Fin d → Nat)
    (m : Int → Bool) (cap z : Nat) (grid : Powers m (base.eval v) (lim.eval v) cap)
    (ww : width.eval v ≤ lim.eval v) (cc : c.eval v ≤ lim.eval v)
    (xx : x.eval v ≤ c.eval v) (room : a.eval v + width.eval v ≤ cap)
    (fits : z < 2 ^ width.eval v)
    (raw : view m (a.eval v) (width.eval v) = Code.field (width.eval v) z) :
    (clippedRel base lim a width c x).holds v m cap ↔ x.eval v = min z (c.eval v) := by
  have smaller : (∃ j < c.eval v,
      (exactNat base.up lim.up a.up width.up index).holds (extend v j) m cap) ↔ z < c.eval v := by
    have term (j : Nat) (hj : j < c.eval v) :
        (exactNat base.up lim.up a.up width.up index).holds (extend v j) m cap ↔ j=z := by
      simpa only [Term.lifted, index_value] using
        literal_match base.up lim.up a.up width.up index (extend v j) m cap z
          (by simpa only [Term.lifted] using grid) (by simpa only [Term.lifted] using ww)
          (by rw [index_value, Term.lifted]; omega) (by simpa only [Term.lifted] using room)
          (by simpa only [Term.lifted] using fits) (by simpa only [Term.lifted] using raw)
    constructor
    · rintro ⟨j,hj,hit⟩
      exact (term j hj).mp hit ▸ hj
    · intro hz
      exact ⟨z, hz, (term z hz).mpr rfl⟩
  change ((_ ∨ x.eval v = c.eval v ∧ ¬ ∃ j < c.eval v, _) ↔ _)
  rw [literal_match base lim a width x v m cap z grid ww (xx.trans cc) room fits raw, smaller]
  omega

def bindClip (base lim a width c : Term d) (body : Plan (d+1)) : Plan d :=
  bind_ (succT c) (clippedRel base.up lim.up a.up width.up c.up index) body

theorem clipBind (base lim a width c : Term d) (body : Plan (d+1)) (v : Fin d → Nat)
    (m : Int → Bool) (cap U z : Nat) (grid : Powers m (base.eval v) (lim.eval v) cap)
    (ww : width.eval v ≤ lim.eval v) (cc : c.eval v ≤ lim.eval v) (uu : lim.eval v+1 ≤ U)
    (room : a.eval v + width.eval v ≤ cap) (fits : z < 2 ^ width.eval v)
    (raw : view m (a.eval v) (width.eval v) = Code.field (width.eval v) z) :
    text_ U m cap (bindClip base lim a width c body) v =
      text_ U m cap body (extend v (min z (c.eval v))) := by
  apply bound_choice (succT c) _ body _ _ _ _ _ (Nat.lt_succ_of_le (min_le_right ..)) (by change c.eval v+1 ≤ U; omega)
  intro j hj
  change j < c.eval v+1 at hj
  simpa only [Term.lifted, index_value] using
    clippedMatch base.up lim.up a.up width.up c.up index (extend v j) m cap z
      (by simpa only [Term.lifted] using grid) (by simpa only [Term.lifted] using ww)
      (by simpa only [Term.lifted] using cc) (by rw [index_value, Term.lifted]; omega)
      (by simpa only [Term.lifted] using room) (by simpa only [Term.lifted] using fits)
      (by simpa only [Term.lifted] using raw)

end Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded.clippedMatch
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.Unbounded.clipBind

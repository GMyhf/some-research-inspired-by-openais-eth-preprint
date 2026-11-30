import Paper7.QuantumOneWaySampling

/-! The unbounded sampler examines the next symbol only on an
undecided cell. Any outcome already produced with a cap agrees with
this same one-way execution on the same finite stream. -/
noncomputable section
namespace Paper7.QuantumOneWay
open QuantumSurd QuantumDyadic QuantumSampler
def read (p a:Pair) (f:Decision→List Bool→A) (t j:ℕ):List Bool→A
  | []=>f (cell p a t j) []
  | b::bs=>match cell p a t j with
    | .zero=>f .zero (b::bs)
    | .one=>f .one (b::bs)
    | .more=>read p a f (t+1) (2*j+b.toNat) bs
def run:{n:ℕ}→QuantumSampler.Tree n→List Bool→Option (Bits n)
  | _,.leaf _,_=>some ()
  | _,.split A B,w=>read (add (total A) (total B)) (total A) (continuation (run A) (run B)) 0 0 w
theorem comparison (p a:Pair) (f g:Decision→List Bool→Option A) (none_:∀v,f .more v=none)
    (included:∀d v y,f d v=some y→g d v=some y) (c t j:ℕ) (w:List Bool) (y:A)
    (done:attempt p a f t j c w=some y):read p a g t j w=some y:=by
  induction c generalizing t j w with
  | zero=>
    change f (cell p a t j) w=some y at done
    cases w with
    | nil=>exact included _ _ _ done
    | cons b bs=>
      cases h:cell p a t j <;>simp only [h] at done <;>simp only [read,h]
      · exact included _ _ _ done
      · exact included _ _ _ done
      · rw [none_] at done;contradiction
  | succ c ih=>
    cases w with
    | nil=>cases h:cell p a t j <;>simp only [attempt,h] at done <;>exact included _ _ _ (by simpa only [h] using done)
    | cons b bs=>
      cases h:cell p a t j <;>simp only [attempt,h] at done <;>simp only [read,h]
      · exact included _ _ _ done
      · exact included _ _ _ done
      · exact ih _ _ _ done
theorem retained (F:QuantumSampler.Tree n) (cap:ℕ) (w:List Bool) (y:Bits n) (done:stream cap F w=some y):run F w=some y:=by
  induction F generalizing w with
  | leaf=>exact done
  | split A B ih jh=>
    apply comparison _ _ (continuation (stream cap A) (stream cap B)) (continuation (run A) (run B))
      (fun _=>rfl) _ cap 0 0 w y done
    intro d v o h
    cases d with
    | more=>contradiction
    | zero=>
      cases first_:stream cap A v with
      | none=>simp [continuation,first_] at h
      | some u=>simpa only [continuation,first_,ih v u first_] using h
    | one=>
      cases first_:stream cap B v with
      | none=>simp [continuation,first_] at h
      | some u=>simpa only [continuation,first_,jh v u first_] using h
#print axioms retained
end Paper7.QuantumOneWay
end

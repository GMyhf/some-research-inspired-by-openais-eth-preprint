import Paper7.DNNFNiceData
import Mathlib.Tactic.FinCases

/-! Five bounded-fan-in gate positions per bag and state, with all references
to child messages shared. A row rejected by the stored local table returns
false. A forget row uses two literals, two independent products and one OR. -/

namespace Paper7.DNNF

variable {V : Type} [DecidableEq V] {N w : ℕ}

inductive Part where
  | low | high | left | right | result
  deriving DecidableEq

def Part.number : Part ≃ Fin 5 where
  toFun
    | .low => 0 | .high => 1 | .left => 2 | .right => 3 | .result => 4
  invFun i := if i=0 then .low else if i=1 then .high else if i=2 then .left else if i=3 then .right else .result
  left_inv p := by cases p <;> decide
  right_inv i := by fin_cases i <;> decide

abbrev Addr (N w : ℕ) := (Fin N × Fin (2^w)) × Part

def addrCode (N w : ℕ) : Addr N w ≃ Fin ((N*2^w)*5) :=
  (Equiv.prodCongr finProdFinEquiv Part.number).trans finProdFinEquiv

def entry (i : Fin N) (a : Fin (2^w)) (p : Part) : Addr N w := ((i,a),p)

def pair (u z : A) (b : Bool) : A := if b then z else u

theorem addr_prev {i j : Fin N} (h : j.val<i.val) (a b : Fin (2^w)) (p q : Part) :
    ((addrCode N w) (entry j b p)).val < ((addrCode N w) (entry i a q)).val := by
  exact prod_earlier (prod_earlier h b a) (Part.number p) (Part.number q)

theorem addr_local (i : Fin N) (a : Fin (2^w)) (p q : Part) (h : (Part.number p).val<(Part.number q).val) :
    ((addrCode N w) (entry i a p)).val < ((addrCode N w) (entry i a q)).val :=
  prod_local _ h

def Nice.childAddr (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w)
    (i : Fin N) (k : Fin (2^w)) (j : Fin i.val) (b : Bool) : Addr N w :=
  entry (down i j) (T.rowCode hw (down i j) (T.childRow i (down i j) (T.decode hw i k) b)) .result

def Nice.cell (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w)
    (a : Addr N w) : Gate V (Addr N w) := by
  let i := a.1.1
  let k := a.1.2
  let sub := T.childAddr hw i k
  exact match a.2 with
  | .low => match T.step i with | .forget v _ => .lit v false | _ => .const false
  | .high => match T.step i with | .forget v _ => .lit v true | _ => .const false
  | .left => match T.step i with
    | .forget _ j => .branch true (pair (entry i k .low) (sub j false))
    | _ => .const false
  | .right => match T.step i with
    | .forget _ j => .branch true (pair (entry i k .high) (sub j true))
    | _ => .const false
  | .result => if T.decode hw i k ∈ T.rows i then match T.step i with
    | .leaf => .const true
    | .pass j => .branch false (pair (entry i k .low) (sub j false))
    | .forget _ _ => .branch false (pair (entry i k .left) (entry i k .right))
    | .join j z => .branch true (pair (sub j false) (sub z false))
    else .const false

set_option maxHeartbeats 1200000 in
theorem Nice.cell_earlier (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w)
    (a : Addr N w) (op : Bool) (f : Bool→Addr N w) (h : T.cell hw a=.branch op f) (b : Bool) :
    ((addrCode N w) (f b)).val < ((addrCode N w) a).val := by
  classical
  rcases a with ⟨⟨i,k⟩,p⟩
  have child (j : Fin i.val) (s : Bool) (q : Part) :
      ((addrCode N w) (T.childAddr hw i k j s)).val < ((addrCode N w) (entry i k q)).val :=
    addr_prev j.isLt _ _ _ _
  cases hp : T.step i <;> cases p <;> by_cases allowed : T.decode hw i k∈T.rows i <;>
    simp [cell,hp,allowed] at h
  all_goals obtain ⟨_,rfl⟩ := h
  all_goals cases b <;> first | exact child _ _ _ | apply addr_local; decide

def Nice.table (T : Nice V N) (hw : ∀ i, (T.bag i).card≤w) : GateTable V (Addr N w) ((N*2^w)*5) where
  code := addrCode N w
  node := T.cell hw
  earlier := T.cell_earlier hw
  output := entry T.root (T.rowCode hw T.root (fun _ => false)) .result

@[simp] theorem scope_branch_pair (U : A→Finset V) (op : Bool) (a b : A) :
    (Gate.branch op (pair a b)).scope U=U a∪U b := rfl

omit [DecidableEq V] in
@[simp] theorem sem_and_pair (x : V→Bool) (P : A→Prop) (a b : A) :
    (Gate.branch true (pair a b)).sem x P ↔ P a ∧ P b := by
  exact ⟨fun h => ⟨h false,h true⟩,fun h s => by cases s; exact h.1; exact h.2⟩

omit [DecidableEq V] in
@[simp] theorem sem_or_pair (x : V→Bool) (P : A→Prop) (a b : A) :
    (Gate.branch false (pair a b)).sem x P ↔ P a ∨ P b := by
  constructor
  · rintro ⟨s,hs⟩
    cases s
    · exact .inl hs
    · exact .inr hs
  · rintro (h | h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩

end Paper7.DNNF

#print axioms Paper7.DNNF.Nice.cell_earlier

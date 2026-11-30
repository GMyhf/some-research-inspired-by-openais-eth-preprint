import Paper7.DNNFOriginalSparseCoordinates

/-! Read a padded canonical bag directly from raw original name pins.
Inactive zero words cannot alias an active literal numbered zero. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinaryFile OrdinaryFile.Writer BitStream WordSimulation BitRows
variable {I : Type} {a w : ℕ}

def fields {α : Type} {a : ℕ} (name : α→ℕ) (x : Option α) : Port a→Bool
  | .present => x.isSome
  | .bit j => (x.elim 0 name).testBit j.val

theorem sort_bits {V : Type} {m a : ℕ} (e : V ≃ Fin m) (eq : addressWidth m = a)
    (w q : ℕ) (names : Fin q→V) (input : Fin q × Fin a→Bool)
    (encoded : ∀ i h,input (i,h) = (e (names i)).val.testBit h.val) (j : Fin w) (p : Port a) :
    (sortBlock a w q).run input (j,p) =
      fields (fun x => (e x).val) (sort e (List.ofFn names))[j.val]? p := by
  subst a
  have same : input = rawPins e names := funext (fun ⟨j,k⟩ => encoded j k)
  rw [same,sortBlock_value]
  unfold bankPins
  cases (sort e (List.ofFn names))[j.val]? <;> cases p <;> rfl

def order (a : ℕ) : BitVec a ≃ Fin (2^a) := BitVec.equivFin.toEquiv

def rawBank (w : ℕ) (raw : List (BitRows.Name I a)) : Block I (Bank a w) :=
  (sortBlock a w raw.length).reindex (fun (i,j) => raw.get i j)

def words (v : I→Bool) (raw : List (BitRows.Name I a)) := sort (order a) (raw.map (keyValue v))

def wordBank (w : ℕ) (xs : List (BitVec a)) : Bank a w→Bool := fun (i,p) => fields BitVec.toNat xs[i.val]? p

theorem rawBank_value (v : I→Bool) (w : ℕ) (raw : List (BitRows.Name I a)) :
    (rawBank w raw).run v = wordBank w (words v raw) := by
  funext z
  obtain ⟨j,p⟩ := z
  change (sortBlock _ _ _).run _ _ = _
  have H := sort_bits (order a) (Nat.clog_pow 2 a (by decide)) w raw.length
    (fun i => keyValue v (raw.get i)) (v ∘ (fun (i,j) => raw.get i j))
    (fun i h => (bitWord_digit (v ∘ raw.get i) h).symm) j p
  have M : List.ofFn (fun i => keyValue v (raw.get i)) = raw.map (keyValue v) := List.ofFn_getElem_eq_map raw (keyValue v)
  rw [M] at H
  exact H

theorem rawBank_cost (w : ℕ) (raw : List (BitRows.Name I a)) : (rawBank w raw).gates≤1+raw.length*(1+w*(23*a+8)) := by
  rw [rawBank,Block.gates_reindex]
  exact sortBlock_cost .. 

def rankedValue (w : ℕ) (xs : List (BitVec a)) (r : Fin (2^w)) (x : BitVec a) :=
  (List.finRange w).any (fun j => decide (xs[j.val]?=some x) && valueBits r j)

def gather (w : ℕ) (r : Fin (2^w)) (x : BitRows.Name I a) : Block (I ⊕ Bank a w) Unit :=
  anyG (fun j => if valueBits r j then Block.combine (· && ·) (.input (.inr (j,.present)))
    (Block.equal a (fun k => Sum.inl (x k)) (fun k => .inr (j,.bit k))) else .constant false) (List.finRange w)

theorem gather_value (v : I→Bool) (w : ℕ) (r : Fin (2^w)) (x : BitRows.Name I a) (xs : List (BitVec a)) :
    (gather w r x).run (Sum.elim v (wordBank w xs)) () = rankedValue w xs r (keyValue v x) := by
  simp only [gather,anyG_run,rankedValue]
  apply congrArg ((List.finRange w).any)
  funext j
  cases bit : valueBits r j with
  | false => simp [Block.run]
  | true =>
    cases elem : xs[j.val]? with
    | none => simp [wordBank,fields,elem]
    | some y =>
      simp [wordBank,fields,elem]
      constructor
      · intro eq
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        exact (eq ⟨k,hk⟩).symm.trans (bitWord_digit (v ∘ x) ⟨k,hk⟩).symm
      · rintro rfl k
        exact (bitWord_digit (v ∘ x) k).symm

theorem gather_cost (w : ℕ) (r : Fin (2^w)) (x : BitRows.Name I a) :
    (gather w r x).gates ≤ w*(2*a+3)+1 := by
  have P := anyG_bound (fun j => if valueBits r j then Block.combine (· && ·) (.input (.inr (j,Port.present)))
      (Block.equal a (fun k => Sum.inl (x k)) (fun k => .inr (j,.bit k))) else .constant false)
    (List.finRange w) (2*a+2) (by intro j; cases h : valueBits r j <;> simp [h,Block.gates])
  simpa only [List.length_finRange] using P

def globalIndex (w : ℕ) (xs : List (BitVec a)) (z : BitVec a→Bool) :=
  (bitWord (fun j : Fin w => xs[j.val]?.elim false z)).toFin

theorem gather_global (w : ℕ) (xs : List (BitVec a)) (z : BitVec a→Bool) (fit : xs.length≤w) (x : BitVec a)
    (member : x∈xs) : rankedValue w xs (globalIndex w xs z) x = z x := by
  have atBit (j : Fin w) : valueBits (globalIndex w xs z) j = xs[j.val]?.elim false z := bitWord_digit _ j
  apply Bool.eq_iff_iff.mpr
  simp only [rankedValue,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_eq,atBit]
  constructor
  · rintro ⟨j,hit,yes⟩
    simpa [hit] using yes
  · intro yes
    obtain ⟨j,hit⟩ := List.getElem?_of_mem member
    have small := (List.getElem?_eq_some_iff.mp hit).1
    exact ⟨⟨j,small.trans_le fit⟩,hit,by simpa [hit] using yes⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.rawBank_value
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.gather_global

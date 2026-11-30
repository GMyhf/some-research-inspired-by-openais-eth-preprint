import F5R62PhysicalEmit
import J6R14SpecializedBoxParentFile

set_option autoImplicit false
set_option warningAsError true

namespace Paper6.C1.NativeRails
open F5R60 F5R61 F5R62.PhysicalEmit

variable {V E T : Type}

/-- A literal address is a bit assignment to the actual, listed clause ports.
The distinctness proof for a switch below identifies these with the
distinct-variable ports of the uncontracted source clause. -/
def PortWord (r : Row V E T) := Fin r.length → Bool

/-- Direct lookup in the Boolean satisfaction table of the actual clause
row, before equality/copy constraints are imposed anywhere else. -/
def rowAt (r : Row V E T) (w : PortWord r) : Bool :=
  (List.finRange r.length).any fun i => literalBit r[i].positive (w i)

/-- The source's original literal-table interface, with domains given by
exactly the actual row positions. It contains the source row's signs,
not a table computed separately from a known output value. -/
def literalTable (r : Row V E T) : LiteralPortCompiler.CNF (Fin r.length) :=
  [(List.finRange r.length).map fun i => (i,r[i].positive)]

theorem rowAt_eq_original_table (r : Row V E T) (w : PortWord r) :
    rowAt r w = LiteralPortCompiler.satisfied (literalTable r) w := by
  simp [rowAt, literalTable, LiteralPortCompiler.satisfied, Function.comp_def,
    LiteralPortCompiler.lit, literalBit]

/-- Always enter the first occurrence at one; choose the second physical
occurrence according to the rail. This address does not use any sign. -/
def switchAddress (rail : Bool) : Fin 2 → Bool :=
  Fin.cases true (fun _ => rail)

def switchPortWord (G : RequestGraph V E T) (v : V) (rail : Bool) :
    PortWord (switchRow G v) :=
  switchAddress rail

def switchRead (G : RequestGraph V E T) (v : V) (rail : Bool) : Bool :=
  rowAt (switchRow G v) (switchPortWord G v rail)

theorem switch_address_ports (rail : Bool) :
    switchAddress rail 0 = true ∧ switchAddress rail 1 = rail := by
  decide +revert

theorem switch_ports_distinct (G : RequestGraph V E T) (v : V) :
    ((switchRow G v).map F5R59.Literal.var).Nodup := by
  change ([.inl (.sw v 0),.inl (.sw v 1)] : List (PhysicalVar V E T)).Nodup
  simp

/-- The scope and hence both native local addresses are identical when
input signs are changed. -/
theorem switch_scope_sign_independent (G : RequestGraph V E T) (s : V → Bool) (v : V) :
    (switchRow { G with available := s } v).map F5R59.Literal.var =
      (switchRow G v).map F5R59.Literal.var := rfl

def switchExtend (y : Fin 2 → Bool) : PrivatePos V E T → Bool
  | .sw _ i => y i
  | _ => false

theorem switch_lookup_eq_actual_row (G : RequestGraph V E T) (v : V) (y : Fin 2 → Bool) :
    rowAt (switchRow G v) y =
      rowEval (assignment (switchExtend y) (false,false)) (switchRow G v) := by
  change (List.finRange 2).any (fun i : Fin 2 =>
    literalBit (switchRow G v)[i].positive (y i)) = _
  rw [show List.finRange 2 = [(0 : Fin 2),1] by decide]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rw [switch_row_exact G v]
  change (literalBit false (y 0) || literalBit (G.available v) (y 1)) =
    ((!y 0) || literalBit (G.available v) (y 1))
  cases y 0 <;> rfl

/-- A Boolean source query reads the actual two-literal row in its
uncontracted port order, including the off-diagonal negative-rail address. -/
theorem switchRead_correct (G : RequestGraph V E T) (v : V) (rail : Bool) :
    switchRead G v rail = (if rail then G.available v else !(G.available v)) := by
  unfold switchRead
  rw [switch_lookup_eq_actual_row, switch_row_exact]
  have hz := (switch_address_ports rail).1
  have ho := (switch_address_ports rail).2
  change (!switchAddress rail 0 || literalBit (G.available v) (switchAddress rail 1)) = _
  rw [hz,ho]
  cases G.available v <;> cases rail <;> rfl

theorem actual_switch_dual_rails (G : RequestGraph V E T) (v : V) :
    (switchRead G v true, switchRead G v false) = (G.available v, !(G.available v)) := by
  simp only [switchRead_correct, if_true, Bool.false_eq_true, if_false]

/-- The second address is locally legal by its type, even though a
globally cycle-consistent assignment cannot realize those two bits. -/
theorem off_diagonal_cannot_satisfy_copy_cycles (G : RequestGraph V E T)
    (D : PrintedCycles G) (v : V) (b : PrivatePos V E T → Bool)
    (detached : Bool × Bool) (h0 : b (.sw v 0) = true) (h1 : b (.sw v 1) = false) :
    ¬ PhysicalPrinted G D b detached := by
  intro H
  have eq := printed_cycle_copyback G D b H.2.1
  have matchBits : b (.sw v 0) = b (.sw v 1) :=
    (congrFun eq (.sw v 0)).trans (congrFun eq (.sw v 1)).symm
  rw [h0,h1] at matchBits
  cases matchBits

theorem switch_row_emitted [DecidableEq V] [DecidableEq T]
    (G : RequestGraph V E T) (vs : Listing V) (es : Listing E) (ts : Listing T) (v : V) :
    switchRow G v ∈ f1ActualCNF G vs es ts := by
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨v,vs.all v,rfl⟩

/-- The vertex's ordinal in the public listing is also the row address
in every sign version of the emitted source. -/
theorem switch_row_at_fixed_index [DecidableEq V] [DecidableEq T]
    (G : RequestGraph V E T) (vs : Listing V) (es : Listing E) (ts : Listing T)
    (i : Fin vs.elems.length) (s : V → Bool) :
    (f1ActualCNF {G with available := s} vs es ts)[i.val]? =
      some (switchRow {G with available := s} vs.elems[i.val]) := by
  unfold f1ActualCNF baseRows
  have hi : i.val < (vs.elems.map (switchRow {G with available := s})).length := by
    rw [List.length_map]
    exact i.isLt
  rw [List.getElem?_append_left (Nat.lt_of_lt_of_le hi
    (show (vs.elems.map (switchRow {G with available := s})).length ≤
      (vs.elems.map (switchRow {G with available := s}) ++
        (es.elems.flatMap (edgeRows {G with available := s}) ++
         ts.elems.flatMap (tripleRows {G with available := s}))).length by simp))]
  rw [List.getElem?_append_left hi]
  simp [i.isLt]

/-- In the emitted F1 source, the two reads are at one fixed row ordinal
and the two fixed native port words, prior to any global cycle constraints. -/
theorem emitted_switch_lookup_for_all_signs [DecidableEq V] [DecidableEq T]
    (G : RequestGraph V E T) (vs : Listing V) (es : Listing E) (ts : Listing T)
    (i : Fin vs.elems.length) :
    ∀ (s : V → Bool) (rail : Bool), ∃ r : Row V E T,
      (f1ActualCNF {G with available := s} vs es ts)[i.val]? = some r ∧
      r = switchRow {G with available := s} vs.elems[i.val] ∧
      r.map F5R59.Literal.var = (switchRow G vs.elems[i.val]).map F5R59.Literal.var ∧
      rowAt (switchRow {G with available := s} vs.elems[i.val])
        (switchPortWord {G with available := s} vs.elems[i.val] rail) =
          (if rail then s vs.elems[i.val] else !(s vs.elems[i.val])) := by
  intro s rail
  exact ⟨_,switch_row_at_fixed_index G vs es ts i s,rfl,
    switch_scope_sign_independent G s _,
    switchRead_correct {G with available := s} _ rail⟩

/-- Literal signed unary pin at its single actual port. -/
def pinRead (sign rail : Bool) : Bool := literalBit sign rail

theorem pinRead_correct (sign rail : Bool) :
    pinRead sign rail = (if rail then sign else !sign) := by cases sign <;> cases rail <;> rfl

theorem actual_pin_dual_rails (sign : Bool) :
    (pinRead sign true, pinRead sign false) = (sign,!sign) := by
  simp only [pinRead_correct, if_true, Bool.false_eq_true, if_false]

section OrientedPin
open scoped Polynomial
open Polynomial J6R9Recursive J6R10Repack J6R14SpecializedBox J8Physical
variable {Packet R S U G : Type} {P : U → Type} {L : ℕ}
variable (d : Layout Packet R S U G P L)

/-- Both constant assignments have exactly the uncontracted unary column's
native dependent address type. In particular they need not extend a
satisfying assignment of the entire contracted graph. -/
def nativePinAddress (s : S) (rail : Bool) :
    ParentPorts (orientedNetwork d) (.inr (.inl s)) → Bool := fun _ => rail

theorem native_pin_address_distinct (s : S) :
    nativePinAddress d s true ≠ nativePinAddress d s false := by
  intro h
  have bad := congrFun h (pinIncidence d s)
  cases bad

/-- Actual Appendix D oriented source read, at its tagged creation
precision, from the signed unary pin in the existing entry file. -/
theorem actual_native_pin_read (f : ℤ[X]) (ell p : ℕ) (F : OldTables d)
    (sign : S→Bool) (hf : f.Monic) (s : S) (rail : Bool) :
    (orientedEntryFile d f ell p F sign (.inr (.inl s))).read hf p (nativePinAddress d s rail)
      = if (if rail then sign s else !(sign s)) then 1 else 0 := by
  rw [oriented_entry_read]
  change (if decide (rail = sign s) then _ else _) = _
  cases sign s <;> cases rail <;> rfl
end OrientedPin

#print axioms switch_ports_distinct
#print axioms rowAt_eq_original_table
#print axioms switch_scope_sign_independent
#print axioms switch_lookup_eq_actual_row
#print axioms switchRead_correct
#print axioms actual_switch_dual_rails
#print axioms off_diagonal_cannot_satisfy_copy_cycles
#print axioms switch_row_emitted
#print axioms switch_row_at_fixed_index
#print axioms emitted_switch_lookup_for_all_signs
#print axioms pinRead_correct
#print axioms actual_pin_dual_rails
#print axioms native_pin_address_distinct
#print axioms actual_native_pin_read

end Paper6.C1.NativeRails

import Paper7.GlobalParityPinOrderFile
import Paper7.GlobalParityFinalIncidences

/-! Addresses in a chronological permission file. The unit is the first
clause of its two-clause block. Ordered occurrence cloning preserves its
row and slot and prints its chronological literal number. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedPins
open DefinitionalCNF CNFCloning OrdinaryPermissions GlobalParityOrderedPermissions
open GlobalParityChronologicalNames PermissionDiagonalOrder GlobalParityFinalIncidences
open scoped Classical

variable {I X : Type} {k : ℕ}

def slot (o : I≃Fin k) (F : CNF X) (i : I) := F.length+(o i).val*2

theorem unit (o : I≃Fin k) (F : CNF X) (q : I→X) (w s : I→Bool) (i : I) :
    (body o F q w s)[slot o F i]? = some [(Sum.inr i,s i)] := by
  let z : ℕ→I := fun j=>if h:j<k then o.symm ⟨j,h⟩ else i
  let g := fun j=>gates (q (z j)) (z j) (w (z j)) (s (z j))
  have sz (j : ℕ) : (g j).length=2 := rfl
  have at_ (j : Fin k) : z j.val=o.symm j := dif_pos j.isLt
  have cut : (rename (Sum.inl (β:=I)) F).length=F.length := List.length_map _
  rw [body,slot,List.getElem?_append_right (by rw [cut];omega),cut,Nat.add_sub_cancel_left]
  unfold flatten_
  rw [GlobalParityPinOrderFile.columns k _ g (fun j=>by dsimp only [g];rw [at_])]
  have h:=GlobalParityPermissionOffsets.entry g 2 sz k (o i).val 0 (o i).isLt (by decide)
  rw [Nat.add_zero] at h
  rw [h]
  dsimp only [g]
  rw [at_,Equiv.symm_apply_apply]
  rfl

variable (o : I≃Fin k) (F : CNF X) (q : I→X) (w s : I→Bool)

def row (i : I) : Fin (body o F q w s).length :=
  ⟨slot o F i,(List.getElem?_eq_some_iff.mp (unit o F q w s i)).choose⟩

theorem row_value (i : I) : (body o F q w s)[row o F q w s i]=[(Sum.inr i,s i)] :=
  (List.getElem?_eq_some_iff.mp (unit o F q w s i)).choose_spec

def source : I ↪ Position (body o F q w s) where
  toFun i := ⟨row o F q w s i,⟨0,by rw [row_value];exact Nat.zero_lt_succ 0⟩⟩
  inj' i j h := by
    have e := congrArg (fun p : Position (body o F q w s)=>p.1.val) h
    change F.length+(o i).val*2=F.length+(o j).val*2 at e
    exact o.injective (Fin.ext (by omega))

theorem original_bit (i : I) :
    ((body o F q w s)[(source o F q w s i).1][(source o F q w s i).2]).2=s i := by
  let r:=row o F q w s i
  have hr : (body o F q w s)[r]=[(Sum.inr i,s i)] := row_value o F q w s i
  have at0 := congrArg (fun xs : Clause (X⊕I)=>xs[0]?) hr
  change (body o F q w s)[r][0]?=some (Sum.inr i,s i) at at0
  rw [List.getElem?_eq_getElem (show 0<(body o F q w s)[r].length by rw [hr];exact Nat.zero_lt_succ 0)] at at0
  exact congrArg Prod.snd (Option.some.inj at0)

section Indexed
variable {V : Type} [Fintype V] [DecidableEq V] (H : CNF V)

def printedRow (r : Fin H.length) :=
  List.ofFn (fun j : Fin H[r].length=>(numbering H ⟨r,j⟩,H[r][j].2))

theorem read_row (r : Fin H.length) : (indexed H)[r.val]?=some (printedRow H r) := by
  let b:=GlobalParityOrderedOccurrence.body H (secondOrder H) (GlobalParitySecondTargets.signs H)
  have inside : r.val<b.length := by simpa only [b,GlobalParityOrderedOccurrence.body,List.length_ofFn] using r.isLt
  unfold indexed rename GlobalParityOrderedOccurrence.formula
  rw [List.getElem?_map,List.getElem?_append_left inside]
  simp only [b,GlobalParityOrderedOccurrence.body,List.getElem?_ofFn,dif_pos r.isLt,Option.map_some,
    List.map_ofFn,Function.comp_def,second_id,GlobalParitySecondTargets.signs,printedRow]

def copiedRow (r : Fin H.length) : Fin (indexed H).length :=
  ⟨r.val,(List.getElem?_eq_some_iff.mp (read_row H r)).choose⟩

theorem copied_row (r : Fin H.length) : (indexed H)[copiedRow H r]=printedRow H r :=
  (List.getElem?_eq_some_iff.mp (read_row H r)).choose_spec

theorem copied_width (r : Fin H.length) : (indexed H)[copiedRow H r].length=H[r].length := by
  rw [copied_row,printedRow,List.length_ofFn]

def copy : Position H ↪ Position (indexed H) where
  toFun p := ⟨copiedRow H p.1,⟨p.2.val,by rw [copied_width];exact p.2.isLt⟩⟩
  inj' p q e := by
    have i:=congrArg (fun a : Position (indexed H)=>a.1.val) e
    have j:=congrArg (fun a : Position (indexed H)=>a.2.val) e
    change p.1.val=q.1.val at i
    change p.2.val=q.2.val at j
    rcases p with ⟨p,b⟩;rcases q with ⟨q,c⟩
    have e':p=q:=Fin.ext i;subst q
    exact congrArg (Sigma.mk p) (Fin.ext j)

theorem copied_literal (p : Position H) :
    (indexed H)[(copy H p).1][(copy H p).2]=(numbering H p,H[p.1][p.2].2) := by
  have read_:=congrArg (fun xs=>xs[p.2.val]?) (copied_row H p.1)
  change (indexed H)[copiedRow H p.1][p.2.val]?=(printedRow H p.1)[p.2.val]? at read_
  rw [List.getElem?_eq_getElem (show p.2.val<(indexed H)[copiedRow H p.1].length by rw [copied_width];exact p.2.isLt)] at read_
  simpa only [printedRow,List.getElem?_ofFn,dif_pos p.2.isLt,Option.some.injEq] using read_

end Indexed
end Paper7.OrdinaryMenuPublic.OrderedPins
#print axioms Paper7.OrdinaryMenuPublic.OrderedPins.original_bit
#print axioms Paper7.OrdinaryMenuPublic.OrderedPins.copied_literal

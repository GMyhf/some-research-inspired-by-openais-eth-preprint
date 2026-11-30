import MeasuredOldLiteral
import Paper7.NativeDfsMeasuredIteration

namespace Paper7.DiagonalCompose.MeasuredEdges.Inverse
open DefinitionalCNF CNFCloning PermissionDiagonalOrder
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open GlobalLayout
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

abbrev Locate := (q : SignedThree) × Fin (total q.cnf)

noncomputable def target (a : Locate) : Position a.1.cnf :=
  (numbering a.1.cnf).symm a.2

theorem target_index (a : Locate) :
    total (a.1.cnf.take (target a).1.val)+(target a).2.val=a.2.val := by
  exact ((PermissionExposedSourceOrdinal.position a.1.cnf (target a)).symm).trans
    (congrArg Fin.val ((numbering a.1.cnf).apply_symm_apply a.2))

theorem totals_mono {V : Type} (F : CNF V) {a b : Nat} (h : a ≤ b) :
    total (F.take a) ≤ total (F.take b) := by
  have ab : (F.take b).take a = F.take a := by rw [List.take_take, Nat.min_eq_left h]
  have sum : total ((F.take b).take a)+total ((F.take b).drop a)=total (F.take b) := by
    unfold total
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  rw [ab] at sum
  omega

theorem total_next {V : Type} (F : CNF V) (c : Fin F.length) :
    total (F.take (c.val+1)) = total (F.take c.val)+F[c].length := by
  rw [List.take_succ_eq_append_getElem c.isLt]
  simp [total]

abbrev Visit := (a:Locate) × {c : Fin a.1.cnf.length // c.val ≤ (target a).1.val}

def saved (a : Locate) (c : Nat) (slot : Word) : Word :=
  pair (pair a.1.toSigned.raw (tally a.2.val)) (pair (tally c) slot)

theorem at_end (t : Visit) :
    t.1.2.val+1 ≤ total (t.1.1.cnf.take (t.2.val.val+1)) ↔
      t.2.val.val=(target t.1).1.val := by
  constructor
  · intro bound
    by_contra! ne
    have lt : t.2.val.val + 1 ≤ (target t.1).1.val := by have := t.2.property; omega
    have m := totals_mono t.1.1.cnf lt
    have z := target_index t.1
    omega
  · intro eq
    have eq' : t.2.val = (target t.1).1 := Fin.ext eq
    rw [eq', total_next]
    have z := target_index t.1
    have lt := (target t.1).2.isLt
    omega

/-- Actual raw-clause scan step, stopped by measured prefix and arity.
No original literal coordinate, match mask or clause offsets input. -/
theorem printer :
    Prints (fun t : Visit => false :: saved t.1 t.2.val.val [])
      (fun t : Visit =>
        if t.2.val.val=(target t.1).1.val then
          true :: saved t.1 t.2.val.val (tally (t.1.2.val-total (t.1.1.cnf.take t.2.val.val)))
        else false :: saved t.1 (t.2.val.val+1) []) := by
  let src := fun t : Visit => false :: saved t.1 t.2.val.val []
  let prev := fun t : Visit => saved t.1 t.2.val.val []
  let row := fun t : Visit => (⟨t.1.1.job,t.2.val⟩ : CNFPorts.Row)
  let pos := fun t : Visit => t.1.2.val
  let before := fun t : Visit => total (t.1.1.cnf.take t.2.val.val)
  let arity := fun t : Visit => t.1.1.cnf[t.2.val].length
  have x : Prints src prev := dropOne (fun _ => false) prev
  have head : Prints src (fun t : Visit => pair t.1.1.toSigned.raw (tally (pos t))) := x.first
  have c : Prints src (fun t : Visit => tally t.2.val.val) := x.second.first
  have rowIn : Prints src (CNFPorts.rowFile ∘ row) := head.first.both c
  have pBefore : Prints src (fun t => tally (before t)) := rowIn.then_ (CNFPorts.before.reindex row)
  have pArity : Prints src (fun t => tally (arity t)) := rowIn.then_ (CNFPad.arity_file.reindex (CNFPorts.row ∘ row))
  have pOrdinal : Prints src (fun t => tally (pos t)) := head.second
  have pEnd : Prints src (fun t => tally (before t+arity t)) := pBefore.tallyAdd pArity
  have cond := NativePublicNumbers.sub src (fun t => pos t+1) (fun t=>before t+arity t) pOrdinal.successor pEnd
  have slot := NativePublicNumbers.sub src pos before pOrdinal pBefore
  have yes := (head.both (c.both slot)).tag true
  have no := (head.both (c.successor.both (constant src []))).tag false
  apply (cond.ifEmpty yes no).congr
  intro t
  have law : pos t + 1 - (before t + arity t) = 0 ↔ t.2.val.val=(target t.1).1.val := by
    rw [Nat.sub_eq_zero_iff_le]
    change _ ≤ total (t.1.1.cnf.take t.2.val.val) + t.1.1.cnf[t.2.val].length ↔ _
    rw [← total_next]
    exact at_end t
  simp only [tally, List.length_replicate, law, saved, pos, before]

#print axioms target_index
#print axioms at_end
#print axioms printer
end Paper7.DiagonalCompose.MeasuredEdges.Inverse

import NativeDescriptor
import NativeLocalBranches
import Paper7.NativeValueCNFRows

/-! Selected original clause signs from the original signed CNF, through
the frozen physical cursor and one fixed finite ordered loop. Only a
certified numeric row selection remains at the native request boundary. -/
noncomputable section
namespace Paper7.DiagonalCompose.LocalBranches
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open NativeValueOracle.CNFPad (Job raw Row)

theorem selected_signs :
    Prints NativeValueOracle.CNFPad.source
      (fun r : Row => r.1.F[r.2].map Prod.snd) := by
  let f := fun (r : Row) (j : Fin r.length) => [r.1.F[r.2][j].2]
  have each : Prints
      (fun z : (r : Row) × Fin r.length =>
        pair (NativeValueOracle.CNFPad.source z.1) (tally z.2.val))
        (fun z=>f z.1 z.2) := NativeValueOracle.CNFPad.sign_file
  apply (ChoiceGrid.collect NativeValueOracle.CNFPad.source Row.length f
    NativeValueOracle.CNFPad.arity_file each).congr
  intro r
  change (List.finRange (r.1.F[r.2].length)).flatMap (fun j => [r.1.F[r.2][j].2]) = _
  refine (NativeValueOracle.CNFPad.from_list (r.1.F[r.2]) (fun x => [x.2])).trans ?_
  simp [List.map_eq_flatMap]

theorem on_request {A : Type} (src : A→List Bool) (r : A→Row)
    (rawFile : Prints src (fun i=>raw (r i).1))
    (numericRow : Num src (fun i=>(r i).2.val)) :
    Prints src (fun i=>(r i).1.F[(r i).2].map Prod.snd) :=
  (rawFile.both numericRow).then_ (selected_signs.reindex r)

/-- Turn the measured binary local name into a real unary counter only
within its proved natural cap. This never grants time polynomial in
compact bytes for an arbitrarily large declared index. -/
theorem measured_name {A : Type} (src : A→List Bool) (w i cap : A→Nat)
    (name : Prints src (fun a=>CircuitEncoding.Code.field (w a) (i a)))
    (limit : Num src cap)
    (fits : ∀a,i a<2^w a) (bounded : ∀a,i a≤cap a) :
    Num src i := by
  have exact_ (a : A) :
      BinaryIndex.value (CircuitEncoding.Code.field (w a) (i a))=i a :=
    BinaryIndex.field_val _ _ (fits a)
  apply (NativeValueOracle.CNFPad.bounded_number src _ cap name limit
    (fun a=>by rw [exact_]; exact bounded a)).congr
  intro a
  rw [exact_]


/-- Measure the number of occupied literals by the actual clause cursor. -/
theorem occurrence_tally :
    Num raw (fun p=>PermissionDiagonalOrder.total p.F) := by
  let arity := fun (p : Job) (c : Fin p.m) => p.F[c].length
  apply (ChoiceGrid.sum_file arity NativeValueOracle.CNFPad.count_file
    NativeValueOracle.CNFPad.arity_file).congr
  intro p
  apply congrArg tally
  unfold PermissionDiagonalOrder.total
  rw [←List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map p.F List.length)

/-- No original-clause number or sign list is an additional input: both
are extracted from the raw canonical CNF and the combined vertex name.
The hypotheses assert that the request is a legal original-clause
branch, not a cycle/variable request. -/
theorem original_clause_request {A : Type} (src : A→List Bool) (r : A→Row)
    (w : A→Nat)
    (rawFile : Prints src (fun i=>raw (r i).1))
    (name : Prints src (fun i=>CircuitEncoding.Code.field (w i)
      ((r i).1.n+PermissionDiagonalOrder.total (r i).1.F+(r i).2.val)))
    (declaredCap : ∀i,(r i).1.n≤(raw (r i).1).length)
    (fit : ∀i,(r i).1.n+PermissionDiagonalOrder.total (r i).1.F+(r i).2.val<2^w i)
    (nameCap : ∀i,(r i).1.n+PermissionDiagonalOrder.total (r i).1.F+(r i).2.val≤3*(raw (r i).1).length) :
    Prints src (fun i=>(r i).1.F[(r i).2].map Prod.snd) := by
  let p := fun i=>(r i).1
  let L := fun i=>(raw (p i)).length
  let h := fun i=>PermissionDiagonalOrder.total (p i).F
  have len : Num src L := rawFile.length_
  have origName := rawFile.then_ (NativeValueOracle.CNFPad.variables_binary.reindex p)
  have vars : Num src (fun i=>(p i).n) :=
    measured_name src (fun i=>(p i).b) (fun i=>(p i).n) L origName len
      (fun i=>Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (NativeValueOracle.CNFPad.old_range (p i))) declaredCap
  have hits : Num src h := rawFile.then_ (occurrence_tally.reindex p)
  have clone : Num src (fun i=>(p i).n+h i) := by
    apply (vars.append hits).congr
    intro i
    exact (List.replicate_add ..).symm
  have nameBound : Num src (fun i=>3*L i) := by
    apply (len.append (len.append len)).congr
    intro i
    simp only [tally,←List.replicate_add]
    congr 1
    omega
  have id : Num src (fun i=>(p i).n+h i+(r i).2.val) :=
    measured_name src w _ _ name nameBound fit nameCap
  have row : Num src (fun i=>(r i).2.val) := by
    apply (Capped.totalize
      (MainUniform.Numbers.minus id.computes clone.computes)).congr
    intro i
    simp only [Nat.add_sub_cancel_left]
  exact on_request src r rawFile row

#print axioms selected_signs
#print axioms on_request
#print axioms measured_name
#print axioms occurrence_tally
#print axioms original_clause_request
end Paper7.DiagonalCompose.LocalBranches

import Paper7.NativeValueCNFWidths
import Paper7.NativeValueCNFCursor
import Paper7.AlgebraPermissionExposedInputPointer

/-! All the genuine old clause bytes, rewritten at the new canonical width.
The ordinary machine reads the sign and the full original binary identifier
of every actual literal in order, including repeated variables and empty rows. -/
noncomputable section
namespace Paper7.NativeValueOracle.CNFPad
open NativeDfsControl NativeDfsControl.Files MainUniform Numbers DefinitionalCNF PermissionIndexedFile
  PermissionExposedInputFile CircuitEncoding.Code CircuitLanguages
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 1000000

abbrev Lit:=(r:Row)×Fin r.length
def literalSource (z:Lit):Files.Word:=pair (source z.1) (tally z.2.val)
def Lit.value (z:Lit):Literal (Fin z.1.1.n):=z.1.1.F[z.1.2][z.2]
def Lit.off (z:Lit):ℕ:=pos z.1.1.F z.1.2 z.2.val
private def front (z:Lit):=Classical.choose (split_literal z.1.1.F z.1.2 z.2)
private def back (z:Lit):=Classical.choose (Classical.choose_spec (split_literal z.1.1.F z.1.2 z.2))
private theorem fragment (z:Lit):raw z.1.1=front z++ptr z.1.1.b z.value++back z ∧ (front z).length=z.off:=
  Classical.choose_spec (Classical.choose_spec (split_literal z.1.1.F z.1.2 z.2))

theorem position_:N literalSource Lit.off:=by
  let p:=(copy literalSource).computes
  have b:=p.first.first.then_ (width_file.computes.reindex (fun z:Lit=>z.1.1))
  have a:=p.first.then_ (offset_file.computes.reindex (fun z:Lit=>z.1))
  have len:=p.first.then_ (arity_file.computes.reindex (fun z:Lit=>z.1))
  exact plus (plus (plus a len) (const literalSource 1)) (mul p.second (plus b (const literalSource 1)))

theorem literal_file:Prints literalSource (fun z=>ptr z.1.1.b z.value):=by
  let p:=copy literalSource
  have w:=p.first.first.then_ (width_file.reindex (fun z:Lit=>z.1.1))
  have middle:N literalSource (fun z=>(ptr z.1.1.b z.value).length):=by
    apply w.successor.computes.congr;intro z;simp only [ptr,List.length_cons,field_length]
  have off:N literalSource (fun z=>(front z).length):=position_.congr (fun z=>congrArg tally (fragment z).2.symm)
  have bytes:Computes literalSource (fun z=>front z++(ptr z.1.1.b z.value++back z)):=
    p.first.first.computes.congr (fun z=>(fragment z).1.trans (List.append_assoc ..))
  exact Capped.totalize (between off middle bytes)

theorem name_file:Field literalSource (fun z=>z.1.1.b) (fun z=>z.value.1.val):=
  literal_file.then_ (dropOne (fun z:Lit=>z.value.2) (fun z=>field z.1.1.b z.value.1.val))

theorem sign_file:Prints literalSource (fun z=>[z.value.2]):=by
  let s:=fun z:Lit=>[z.value.2]
  have bytes:Computes literalSource (fun z=>([]:Files.Word)++(s z++field z.1.1.b z.value.1.val)):=literal_file.computes
  exact Capped.totalize (between (l:=fun _:Lit=>([]:Files.Word)) (a:=s) (const _ 0) (const _ 1) bytes)

theorem widened:Prints literalSource (fun z=>ptr z.1.1.target z.value):=by
  let p:=copy literalSource
  have b:=p.first.first.then_ (width_file.reindex (fun z:Lit=>z.1.1))
  have target:=p.first.first.then_ (target_file.reindex (fun z:Lit=>z.1.1))
  have native(z:Lit):z.value.1.val<2^z.1.1.b:=by have:=old_range z.1.1;have h:=z.value.1.isLt;omega
  exact sign_file.append (widen (fun z:Lit=>(brackets z.1.1).1) native b.computes target.computes name_file)

theorem from_list {A B:Type} (xs:List A) (f:A→List B):
    (List.finRange xs.length).flatMap (fun j=>f xs[j])=xs.flatMap f:=by
  have inds:(List.finRange xs.length).map xs.get=xs:=by rw [←List.ofFn_eq_map,List.ofFn_get]
  calc _=((List.finRange xs.length).map xs.get).flatMap f:=by rw [List.flatMap_map];rfl
       _=_:=congrArg (fun ys=>ys.flatMap f) inds

theorem row_file:Prints source (fun r=>row r.1.target r.1.F[r.2]):=by
  let output:=fun (r:Row)(j:Fin r.length)=>ptr r.1.target r.1.F[r.2][j]
  have body:=ChoiceGrid.collect source Row.length output arity_file widened
  apply (arity_file.append ((constant source [false]).append body)).congr
  intro r;change _=List.replicate r.1.F[r.2].length true++[false]++literals r.1.target r.1.F[r.2]
  rw [lits_eq,←List.append_assoc]
  exact congrArg (fun ys=>tally r.length++[false]++ys) (from_list r.1.F[r.2] (ptr r.1.target))

theorem old_clauses:Prints raw (fun p=>clauses p.target p.F):=by
  apply (ChoiceGrid.collect raw Job.m (fun p j=>row p.target p.F[j]) count_file row_file).congr
  intro p;rw [rows_eq];exact from_list p.F (row p.target)

end Paper7.NativeValueOracle.CNFPad
#print axioms Paper7.NativeValueOracle.CNFPad.literal_file
#print axioms Paper7.NativeValueOracle.CNFPad.widened
#print axioms Paper7.NativeValueOracle.CNFPad.old_clauses

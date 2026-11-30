import Paper7.NativeValueCNFRows
import Paper7.NativePublicNumberArithmetic
import Paper7.AlgebraPermissionExposedSourceOrdinal

/-! Standalone uniform source readers for the true subdivided literal
incidences of an ordinary compact signed formula. Each occurrence has
its original chronological position irrespective of empty clauses. -/
noncomputable section
namespace Paper7.GlobalLayout.CNFPorts
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativePublicNumbers NativeDfsLeaf CircuitEncoding.Code
open DefinitionalCNF PermissionDiagonalOrder CNFCloning
attribute [local irreducible] Prints Computes

abbrev Form:={q:CNFPad.Job//q.n≤(CNFPad.raw q).length}
def source (p:Form):=CNFPad.raw p.val
abbrev Row:=(p:Form)×Fin p.val.m
def row (r:Row):CNFPad.Row:=⟨r.1.val,r.2⟩
def rowFile (r:Row):=CNFPad.source (row r)
abbrev Lit:=(r:Row)×Fin (row r).length
def lit (i:Lit):CNFPad.Lit:=⟨row i.1,i.2⟩
def litFile (i:Lit):=CNFPad.literalSource (lit i)
def pos (i:Lit):Position i.1.1.val.F:=⟨i.1.2,i.2⟩
def rank_ (i:Lit):ℕ:=(numbering i.1.1.val.F (pos i)).val

theorem names:Prints source (fun p=>tally p.val.n):=by
  have val_ (p:Form):BinaryIndex.value (field p.val.b p.val.n)=p.val.n:=BinaryIndex.field_val _ _ (by have:=CNFPad.old_range p.val;omega)
  apply (CNFPad.bounded_number source _ (fun p=>(source p).length) (CNFPad.variables_binary.reindex Subtype.val)
    (copy source).length_ (fun p=>?_)).congr
  · intro p;exact congrArg tally (val_ p)
  · exact (val_ p).le.trans p.property

theorem header {A:Type} (s:A→Files.Word) (w c:A→ℕ) (W:Prints s (fun a=>tally (w a))) (C:Prints s (fun a=>tally (c a))):
    Prints s (fun a=>tally (3*w a+1+c a)):=(scale s 3 w W).successor.tallyAdd C

theorem before:Prints rowFile (fun r=>tally (total (r.1.val.F.take r.2.val))):=by
  let width:=fun r:Row=>r.1.val.b
  have W:Prints rowFile (fun r=>tally (width r)):=(copy rowFile).first.then_ (CNFPad.width_file.reindex (fun r:Row=>r.1.val))
  have h:=header rowFile width (fun r:Row=>r.2.val) W (copy rowFile).second
  have diff:=sub rowFile _ _ (CNFPad.offset_file.reindex row) h
  have res:=quotient_from rowFile _ (fun r=>width r+2) (fun r=>Nat.succ_pos (width r+1)) diff W.successor.successor
  apply res.congr;intro r;apply congrArg tally
  change (PermissionExposedInputFile.start r.1.val.F r.2.val-(3*r.1.val.b+1+r.2.val))/(r.1.val.b+2)=_
  rw [PermissionExposedSourceOrdinal.offset _ _ r.2.isLt.le]
  change (3*r.1.val.b+1+r.2.val+total _*(r.1.val.b+2)-(3*r.1.val.b+1+r.2.val))/(r.1.val.b+2)=_
  rw [Nat.add_sub_cancel_left,Nat.mul_div_cancel _ (by omega)]

theorem occurrence:Prints litFile (fun i=>tally (rank_ i)):=by
  have prior:Prints litFile (fun i=>tally (total (i.1.1.val.F.take i.1.2.val))):=
    (copy litFile).first.then_ (before.reindex Sigma.fst)
  apply (prior.tallyAdd (copy litFile).second).congr
  intro i;apply congrArg tally;exact (PermissionExposedSourceOrdinal.position _ (pos i)).symm

theorem count:Prints source (fun p=>tally (total p.val.F)):=by
  let w:=fun p:Form=>p.val.b
  have W:=CNFPad.width_file.reindex (fun p:Form=>p.val)
  have h:=header source w (fun p:Form=>p.val.m) W (CNFPad.count_file.reindex Subtype.val)
  have diff:=sub source _ _ (copy source).length_ h
  have res:=quotient_from source _ (fun p=>w p+2) (fun p=>Nat.succ_pos (w p+1)) diff W.successor.successor
  apply res.congr;intro p;apply congrArg tally
  have eq:(source p).length=3*p.val.b+1+p.val.m+total p.val.F*(p.val.b+2):=PermissionIndexedFile.length p.val.F
  change ((source p).length-(3*p.val.b+1+p.val.m))/(p.val.b+2)=_
  rw [eq,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ (by omega)]

theorem owner:Prints litFile (fun i=>tally (lit i).value.1.val):=by
  have val_ (i:Lit):BinaryIndex.value (field i.1.1.val.b (lit i).value.1.val)=(lit i).value.1.val:=
    BinaryIndex.field_val _ _ (by
      have bound:(lit i).value.1.val < i.1.1.val.n:=(lit i).value.1.isLt
      exact bound.trans ((Nat.le_add_right _ _).trans_lt (CNFPad.old_range i.1.1.val)))
  have vars:Prints litFile (fun i=>tally i.1.1.val.n):=(copy litFile).first.first.then_ (names.reindex (fun i:Lit=>i.1.1))
  apply (CNFPad.bounded_number litFile _ _ (CNFPad.name_file.reindex lit) vars (fun i=>?_)).congr
  · intro i;exact congrArg tally (val_ i)
  · exact (val_ i).le.trans (lit i).value.1.isLt.le

theorem sign:Prints litFile (fun i=>[(lit i).value.2]):=CNFPad.sign_file.reindex lit
end Paper7.GlobalLayout.CNFPorts
#print axioms Paper7.GlobalLayout.CNFPorts.occurrence
#print axioms Paper7.GlobalLayout.CNFPorts.owner
#print axioms Paper7.GlobalLayout.CNFPorts.count

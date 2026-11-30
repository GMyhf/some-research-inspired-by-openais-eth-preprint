import Paper7.OrdinaryMenuParsedLiteral
import Paper7.OrdinaryMenuParsedRows
import Paper7.OrdinaryMenuOneCountFiles

/-! Canonicalize each successful original width-three parse by an ordinary
polynomial-time transducer. The declared-variable cap is measured on the
actual input word, including all redundant pointer bits and leftover data.
Every unused name, empty clause and repeated signed literal is preserved. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF.BoundedView
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open DefinitionalCNF PermissionIndexedFile PermissionExposedInputFile CircuitEncoding.Code
open MainUniform Numbers
attribute [local irreducible] Prints Computes
variable {C e:ℕ}

abbrev Row:=(v:BoundedView C e)×Fin v.view.p.m
def row (r:Row (C:=C) (e:=e)):Cursor.Row:=⟨r.1.view,r.2⟩
def rowSrc (r:Row (C:=C) (e:=e)):=Cursor.src (row r)
def item (r:Row (C:=C) (e:=e)):=r.1.view.p.F[r.2]
abbrev Lit:=(r:Row (C:=C) (e:=e))×Fin (item r).length
def position (z:Lit (C:=C) (e:=e)):Cursor.Lit:=⟨row z.1,z.2⟩
def litSrc (z:Lit (C:=C) (e:=e)):=Cursor.litSrc (position z)

theorem literal_record:Prints (litSrc (C:=C) (e:=e))
    (fun z=>ptr z.1.1.view.p.b (Cursor.value (position z))):=by
  let S:=litSrc (C:=C) (e:=e)
  let job:=fun z:Lit (C:=C) (e:=e)=>z.1.1
  let v:=fun z:Lit (C:=C) (e:=e)=>Cursor.value (position z)
  let field_:=fun z:Lit (C:=C) (e:=e)=>field z.1.1.view.B (v z).1.val
  have seen:Prints S field_:=Cursor.pointer.reindex position
  have code(z:Lit (C:=C) (e:=e)):BinaryIndex.value (field_ z)=(v z).1.val:=
    BinaryIndex.field_val _ _ ((v z).1.isLt.trans z.1.1.view.names)
  have n:Num S (fun z=>z.1.1.view.p.n):=(copy S).first.first.then_ (variable_count.reindex job)
  have old:Num S (fun z=>(v z).1.val):=
    (CNFPad.bounded_number S field_ _ seen n (fun z=>(code z).le.trans (v z).1.isLt.le)).congr
      (fun z=>congrArg tally (code z))
  have w:Num S (fun z=>z.1.1.view.p.b):=(copy S).first.first.then_ (canonical_width.reindex job)
  have name_:=binaryId S _ _ w old (fun z=>(v z).1.isLt.trans_le
    ((Nat.le_add_right z.1.1.view.p.n z.1.1.view.p.m).trans (CNFPad.old_range z.1.1.view.p).le))
  exact (Cursor.sign.reindex position).append name_

theorem row_record:Prints (rowSrc (C:=C) (e:=e)) (fun r=>PermissionExposedInputFile.row r.1.view.p.b (item r)):=by
  let S:=rowSrc (C:=C) (e:=e)
  have n:Num S (fun r=>(item r).length):=Cursor.arity.reindex row
  let f:=fun (r:Row (C:=C) (e:=e)) (i:Fin (item r).length)=>ptr r.1.view.p.b (item r)[i]
  have fields:=ChoiceGrid.collect S _ f n literal_record
  apply (n.append ((constant S [false]).append fields)).congr
  intro r
  change tally (item r).length++([false]++_)=List.replicate (item r).length true++[false]++literals r.1.view.p.b (item r)
  rw [lits_eq,←List.append_assoc]
  exact congrArg (fun ys=>tally (item r).length++[false]++ys) (CNFPad.from_list (item r) (ptr r.1.view.p.b))

theorem normalized:Prints (raw (C:=C) (e:=e)) (fun v=>CNFPad.raw v.view.p):=by
  let S:=raw (C:=C) (e:=e)
  have m:Num S (fun v=>v.view.p.m):=row_count.reindex BoundedView.view
  have bank:Prints S (fun v=>PermissionIndexedFile.clauses v.view.p.b v.view.p.F):=by
    apply (ChoiceGrid.collect S _ (fun v i=>PermissionExposedInputFile.row v.view.p.b v.view.p.F[i]) m row_record).congr
    intro v
    rw [rows_eq]
    exact CNFPad.from_list _ _
  have nr:=binaryId S _ _ canonical_width variable_count (fun v=>by have h:=CNFPad.old_range v.view.p;omega)
  have mr:=binaryId S _ _ canonical_width m (fun v=>by have h:=CNFPad.old_range v.view.p;omega)
  exact (((canonical_width.append (constant S [false])).append nr).append mr).append bank

theorem named:Prints (raw (C:=C) (e:=e)) (fun v=>LiteralFiles.source v.view.p):=
  variable_count.both normalized

theorem original (C e:ℕ):∃g:Files.Word→Files.Word,Prints id g ∧ ∀(w:Files.Word) (p:Formula) (tail:Files.Word),
    PermissionIndexedFile.parse w=some (⟨p.n,p.F⟩,tail) → p.n≤C*(w.length+1)^e → g w=LiteralFiles.source p:=by
  obtain ⟨g,ordinary,correct⟩:=CountingLanguage.extend (named (C:=C) (e:=e))
  refine ⟨g,ordinary,?_⟩
  intro w p tail parsed bound
  obtain ⟨B,ns,ms,word⟩:=accepted parsed
  let v:View:=⟨p,B,tail,ns,ms⟩
  have same:input v=w:=word.symm
  let x:BoundedView C e:=⟨v,by rw [same];exact bound⟩
  exact (congrArg g same).symm.trans (correct x)

#print axioms literal_record
#print axioms normalized
#print axioms named
#print axioms original
end Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF.BoundedView

import Paper7.GlobalLayoutCatalogWriter
import Paper7.GlobalLayoutCNFPorts
import Paper7.AlgebraPermissionExposedParameterField
import Paper7.CircuitBlocksDeployedReversal

/-! Local tables for the physical ordinary CNF. A variable with no ports has
two admissible values. For a clause the only failing port word is the sequence
of complemented literal signs. A binary subdivision column is the same copier
on its two ports. -/
noncomputable section
namespace Paper7.GlobalLayout.CNFLocal
open CNFPorts NativeDfsControl NativeDfsControl.Files NativeValueOracle NativePublicNumbers
open CircuitEncoding.Code NativeBinary NativeDfsLeaf
attribute [local irreducible] Prints Computes

def copies (bs:Files.Word):ℕ:=(if bs=List.replicate bs.length false then 1 else 0)+
    (if bs=List.replicate bs.length true then 1 else 0)
def failWord (r:Row):=r.1.val.F[r.2].map (fun l=> !l.2)
def clause (r:Row) (bs:Files.Word):ℕ:=if bs=failWord r then 0 else 1

variable {A:Type} {s:A→Files.Word}
theorem equal {a b:A→Files.Word} (aa:Prints s a) (bb:Prints s b):Prints s (fun x=>[decide (a x=b x)]):=
  (aa.both bb).then_ (WordCompare.equal.reindex (fun x=>(a x,b x)))

theorem copyFile {a:A→Files.Word} (data_:Prints s a):Prints s (fun x=>tally (copies (a x))):=by
  have run (b:Bool):Prints s (fun x=>List.replicate (a x).length b):=by
    apply (data_.then_ (substitute _ (fun _=>[b]))).congr
    intro x;rw [←List.map_eq_flatMap,List.map_const']
  have one (b:Bool):Prints s (fun x=>tally (if a x=List.replicate (a x).length b then 1 else 0)):=by
    apply (MaskFile.choose (equal data_ (run b)) (constant s (tally 1)) (constant s [])).congr
    intro x;by_cases h:a x=List.replicate (a x).length b
    · rw [if_pos h,decide_eq_true h];rfl
    · rw [if_neg h,decide_eq_false h];rfl
  exact (one false).tallyAdd (one true)

theorem complemented:Prints rowFile failWord:=by
  have neg:Prints litFile (fun i=>[!(lit i).value.2]):=by
    apply (sign.then_ (substitute _ (fun b=>[!b]))).congr
    intro i;rfl
  apply (ChoiceGrid.collect rowFile (fun r=>(row r).length) (fun r j=>[!(lit ⟨r,j⟩).value.2])
    (CNFPad.arity_file.reindex row) neg).congr
  intro r;rw [←List.map_eq_flatMap,←List.ofFn_eq_map];exact List.ofFn_getElem_eq_map (r.1.val.F[r.2]) (fun l=> !l.2)

abbrev C:=CatalogWriter.Call (fun p:Form=>p.val.m)
def req:=CatalogWriter.request source (fun p:Form=>p.val.m)
theorem clauseFile:Prints req (fun c:C=>tally (clause c.1 c.2)):=by
  have no_:Prints req (fun c:C=>failWord c.1):=(copy req).first.then_ (complemented.reindex Prod.fst)
  apply (MaskFile.choose (equal (copy req).second no_) (constant req []) (constant req (tally 1))).congr
  intro c;by_cases h:c.2=failWord c.1 <;>simp [h,clause,tally]

def precision (p:Form):=p.val.n+2
theorem width:Prints source (fun p=>tally (precision p)):=names.successor.successor
def encoded (w n:ℕ):Files.Word:=NativeBinary.encode w (n:FinitePrecision.Word w)
theorem encodeFile (w n:A→ℕ) (ww:Prints s (fun a=>tally (w a))) (nn:Prints s (fun a=>tally (n a)))
    (fit:∀a,n a<2^w a):Prints s (fun a=>encoded (w a) (n a)):=by
  let high:=fun a=>field (w a) (n a)
  have printed:Prints s high:=binaryId s w n ww nn fit
  apply (printed.then_ (CircuitBlocks.Boundary.Deployment.reverse_file.reindex high)).congr
  intro a;dsimp only [Function.comp_apply,high,encoded];rw [PermissionExposedParameterField.field_reverse _ _ (fit a),List.reverse_reverse,NativeBinary.encode_cast]

theorem fits (p:Form) {n:ℕ} (lim:n≤2):n<2^precision p:=by
  exact lim.trans_lt ((by decide:2<2^2).trans_le (Nat.pow_le_pow_right (by decide) (by unfold precision;omega)))

theorem copy_limit (bs:Files.Word):copies bs≤2:=by unfold copies;split_ifs <;> decide
theorem clause_limit (r:Row) (bs:Files.Word):clause r bs≤1:=by unfold clause;split_ifs <;>decide

def copyTable (n:Form→ℕ) (p:Form) (_:Fin (n p)) (bs:Files.Word):Files.Word:=encoded (precision p) (copies bs)
def clauseTable (p:Form) (c:Fin p.val.m) (bs:Files.Word):Files.Word:=encoded (precision p) (clause ⟨p,c⟩ bs)
theorem copyBank (n:Form→ℕ) (size_:Prints source (fun p=>tally (n p))):
    Prints source (fun p=>Catalog.descriptor (copyTable n p) 3):=by
  apply CatalogWriter.writer _ n _ 3 size_
  let s:=CatalogWriter.request source n
  have w:Prints s (fun i:CatalogWriter.Call n=>tally (precision i.1.1)):=(copy s).first.first.then_ (width.reindex (fun i:CatalogWriter.Call n=>i.1.1))
  exact encodeFile _ _ w (copyFile (copy s).second) (fun i=>fits _ (copy_limit i.2))

theorem clauseBank:Prints source (fun p=>Catalog.descriptor (clauseTable p) 3):=by
  apply CatalogWriter.writer _ _ _ 3 (CNFPad.count_file.reindex Subtype.val)
  have w:Prints req (fun c:C=>tally (precision c.1.1)):=(copy req).first.first.then_ (width.reindex (fun c:C=>c.1.1))
  exact encodeFile _ _ w clauseFile (fun c=>fits _ ((clause_limit c.1 c.2).trans (by decide)))

end Paper7.GlobalLayout.CNFLocal
#print axioms Paper7.GlobalLayout.CNFLocal.copyBank
#print axioms Paper7.GlobalLayout.CNFLocal.clauseBank

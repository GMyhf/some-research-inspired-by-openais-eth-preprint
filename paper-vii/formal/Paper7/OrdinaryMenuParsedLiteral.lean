import Paper7.OrdinaryMenuParsedCursor

/-! A named original literal occupies exactly one sign and B pointer bits
after its actual row header. Read the interval after all preceding
literal records at the same advertised width. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF.Cursor
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform Numbers
open PermissionIndexedFile PermissionExposedInputFile DefinitionalCNF CircuitEncoding.Code
attribute [local irreducible] Prints Computes

abbrev Lit:=(r:Row)×Fin r.1.p.F[r.2].length
def litSrc (z:Lit):=pair (src z.1) (tally z.2.val)
def value (z:Lit):Literal (Fin z.1.1.p.n):=z.1.1.p.F[z.1.2][z.2]
def before_ (z:Lit):=literals z.1.1.B (z.1.1.p.F[z.1.2].take z.2.val)
def after_ (z:Lit):=literals z.1.1.B (z.1.1.p.F[z.1.2].drop (z.2.val+1))++tailAt z.1 (z.1.2.val+1)
def word_ (z:Lit):=ptr z.1.1.B (value z)

theorem split_literal (z:Lit):saved z.1=before_ z++(word_ z++after_ z):=by
  let c:=z.1.1.p.F[z.1.2]
  have eq_:c=c.take z.2.val++value z::c.drop (z.2.val+1):=by
    change c=c.take z.2.val++c[z.2.val]::c.drop (z.2.val+1)
    rw [←List.drop_eq_getElem_cons z.2.isLt,List.take_append_drop]
  have bytes:=congrArg (List.flatMap (ptr z.1.1.B)) eq_
  change literals z.1.1.B c++_=_
  rw [lits_eq,bytes]
  simp only [before_,after_,word_,lits_eq,List.flatMap_append,List.flatMap_cons,List.append_assoc,c]

theorem literal_file:Prints litSrc word_:=by
  let S:=litSrc
  have width:Num S (fun z:Lit=>z.1.1.B):=(copy S).first.first.then_ (header_width.reindex (fun z:Lit=>z.1.1))
  have pre:Num S (fun z=>(before_ z).length):=by
    apply (Capped.totalize (mul (copy S).second.computes width.successor.computes)).congr
    intro z
    apply congrArg tally
    change z.2.val*(z.1.1.B+1)=(literals z.1.1.B (z.1.1.p.F[z.1.2].take z.2.val)).length
    rw [literal_length,List.length_take_of_le z.2.isLt.le]
  have size_:Num S (fun z=>(word_ z).length):=by
    apply width.successor.congr
    intro z
    simp only [word_,ptr,List.length_cons,field_length]
  have data_:Prints S (fun z=>before_ z++(word_ z++after_ z)):=
    ((copy S).first.then_ (after_arity.reindex Sigma.fst)).congr split_literal
  have fields:Prints S (fun z=>word_ z++after_ z):=
    (splitMeasured before_ (fun z=>word_ z++after_ z) data_ pre).second
  exact (splitMeasured word_ after_ fields size_).first

theorem pointer:Prints litSrc (fun z=>field z.1.1.B (value z).1.val):=
  literal_file.then_ (dropOne (fun z:Lit=>(value z).2) (fun z=>field z.1.1.B (value z).1.val))

theorem sign:Flag litSrc (fun z=>(value z).2):=
  (splitMeasured (fun z:Lit=>[(value z).2]) (fun z=>field z.1.1.B (value z).1.val)
    literal_file (constant litSrc (tally 1))).first

#print axioms split_literal
#print axioms literal_file
#print axioms pointer
#print axioms sign
end Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF.Cursor

import Paper7.DegreeThreeExactCNF
import Paper7.NativeValueCNFRows

/-! The same exact-one target is generated directly from the project's compact
signed CNF file whenever the number of declared variables is measured by the
input file. The genuine binary pointer is decoded only in the present-slot arm. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.ExactCompact
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open NativeValueOracle PermissionBridgeOrdinary ExactFile ExactGate DefinitionalCNF
open scoped Classical
attribute [local irreducible] Computes Prints
abbrev Inp:={p:CNFPad.Job//p.n≤(CNFPad.raw p).length}
def src (p:Inp):Word:=CNFPad.raw p.val
def n (p:Inp):=p.val.n
def m (p:Inp):=p.val.m
def data_ (p:Inp):Signed (n p) (m p):=ExactGate.source p.val.F
def out (p:Inp):=table (data_ p)

theorem var_count:Prints src (fun p=>tally (n p)):=by
  let f:=fun p:Inp=>CircuitEncoding.Code.field p.val.b p.val.n
  have number (p:Inp):BinaryIndex.value (f p)=n p:=by
    apply BinaryIndex.field_val;have:=CNFPad.old_range p.val;omega
  apply (CNFPad.bounded_number src f (fun p=>(src p).length) (CNFPad.variables_binary.reindex Subtype.val)
    (copy src).length_ (fun p=>?_)).congr
  · intro p;rw [number]
  · rw [number];exact p.property

abbrev At:=Item m
def key_:=key src (n:=m)
def row (u:At):CNFPad.Row:=⟨u.1.val,u.2⟩
theorem read_row:Computes key_ (CNFPad.source∘row):=(copy key_).computes
theorem literal (j:Fin 3) (b:Bool):N key_
    (fun u=>(nameCode (n:=n u.1) (m:=m u.1) (arg (data_ u.1 u.2 j) b)).val):=by
  let yes:=fun u:At=>decide (j.val<(row u).length)
  have count:N key_ (fun u=>(row u).length):=read_row.then_ (CNFPad.arity_file.computes.reindex row)
  apply cases_file key_ _ yes (lt_ (const key_ j.val) count)
  · let v:=Subtype.val (p:=fun u:At=>yes u=false)
    apply (const (key_∘v) (if b then 0 else 1)).congr
    intro u
    have miss:¬j.val<(row u.val).length:=of_decide_eq_false u.property
    change tally _=tally (nameCode (n:=n u.val.1) (m:=m u.val.1)
      (arg ((u.val.1.val.F[u.val.2])[j.val]?) b)).val
    change ¬j.val<u.val.1.val.F[u.val.2].length at miss
    rw [List.getElem?_eq_none (Nat.le_of_not_gt miss)];cases b <;>rfl
  · let V:={u:At//yes u=true}
    let v:V→At:=Subtype.val
    let site:=fun u:V=>(⟨row u.val,⟨j.val,of_decide_eq_true u.property⟩⟩:CNFPad.Lit)
    let s:=key_∘v
    have entry:Computes s (CNFPad.literalSource∘site):=(read_row.reindex v).both (const s j.val)
    have signed:Computes s (fun u=>[if b then (CNFPad.Lit.value (site u)).2 else !(CNFPad.Lit.value (site u)).2]):=by
      have sig:=entry.then_ (CNFPad.sign_file.computes.reindex site)
      cases b with
      | true=>exact sig
      | false=>exact negate sig
    let f:=fun u:V=>CircuitEncoding.Code.field (site u).1.1.b (CNFPad.Lit.value (site u)).1.val
    have decoded (u:V):BinaryIndex.value (f u)=(CNFPad.Lit.value (site u)).1.val:=by
      apply BinaryIndex.field_val;have:=CNFPad.old_range (site u).1.1;have:=(CNFPad.Lit.value (site u)).1.isLt;omega
    have var_:N s (fun u=>(CNFPad.Lit.value (site u)).1.val):=by
      have bits:Prints s f:=Capped.totalize (entry.then_ (CNFPad.name_file.computes.reindex site))
      have cap:Prints s (fun u=>tally (n u.val.1)):=Capped.totalize ((copy key_).computes.first.reindex v |>.then_ (var_count.computes.reindex (fun u:V=>u.val.1)))
      apply (CNFPad.bounded_number s f _ bits cap (fun u=>?_)).computes.congr
      · intro u;rw [decoded]
      · rw [decoded];exact Nat.le_of_lt (CNFPad.Lit.value (site u)).1.isLt
    apply (plus (const s 2) (plus (chooseN signed (const s 1) (const s 0)) (mul (const s 2) var_))).congr
    intro u
    change tally _=tally (nameCode (n:=n u.val.1) (m:=m u.val.1)
      (arg ((u.val.1.val.F[u.val.2])[j.val]?) b)).val
    have present:j.val<u.val.1.val.F[u.val.2].length:=of_decide_eq_true u.property
    rw [List.getElem?_eq_getElem present]
    have eq:(CNFPad.Lit.value (site u))=u.val.1.val.F[u.val.2][j.val]'present:=rfl
    rw [←eq]
    cases b <;>cases h:(CNFPad.Lit.value (site u)).2 <;>simp [arg,lit,nameCode,h,finSumFinEquiv,finProdFinEquiv] <;>rfl

theorem original:Computes src (fun p=>(out p).raw):=
  compiled data_ var_count.computes (CNFPad.count_file.computes.reindex Subtype.val) literal

def models (p:Inp):{x//Holds p.val.F x}≃(out p).Models:=
  ExactGate.original p.val.F p.val.three
theorem live (p:Inp):(out p).Live:=ExactGate.live _
end Paper7.DegreeThreeHamiltonian.ExactCompact
#print axioms Paper7.DegreeThreeHamiltonian.ExactCompact.original
#print axioms Paper7.DegreeThreeHamiltonian.ExactCompact.models

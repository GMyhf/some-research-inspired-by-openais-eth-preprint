import Paper7.DegreeThreeExactRows
import Paper7.MainUniformCnfSource

/-! Bare ordinary signed CNF records to the exact declared positive
table. Three-slot reads respect the true ragged clause lengths; no
padding data is supplied to the machine. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.ExactSource
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open PermissionBridgeOrdinary ExactFile ExactGate DefinitionalCNF
open scoped Classical

structure Input where
  n:ℕ
  formula:CNF (Fin n)
namespace Input
def m (p:Input):ℕ:=p.formula.length
def raw (p:Input):Word:=pair (tally p.n) (pair (tally p.m) (Records.serial (p.formula.map CnfSource.Input.clause)))
def data_ (p:Input):Signed p.n p.m:=ExactGate.source p.formula
def output (p:Input):ExactTable (vars p.n p.m) (clauses p.n p.m):=table p.data_

abbrev At:=Item m
def src:=key raw (n:=m)
def clause (u:At):Clause (Fin u.1.n):=u.1.formula[u.2.val]
theorem record:Computes src (fun u=>CnfSource.Input.clause (clause u)):=by
  let a:=fun u:At=>u.1.formula.map CnfSource.Input.clause
  let i:=fun u:At=>(⟨u.2.val,by simpa only [a,List.length_map] using u.2.isLt⟩:Fin (a u).length)
  have old:Computes src (raw∘Sigma.fst):=(copy src).computes.first
  apply (Records.get_ src a i old.second.second (ordinal raw m)).congr
  intro u;simp only [a,i,List.getElem_map];rfl

theorem name_ (j:Fin 3) (b:Bool):N src
    (fun u=>(nameCode (n:=u.1.n) (m:=u.1.m) (arg (u.1.data_ u.2 j) b)).val):=by
  let yes:=fun u:At=>decide (j.val<(clause u).length)
  have count:N src (fun u=>(clause u).length):=record.first
  apply cases_file src _ yes (lt_ (const src j.val) count)
  · let v:=Subtype.val (p:=fun u:At=>yes u=false)
    apply (const (src∘v) (if b then 0 else 1)).congr
    intro u
    have miss:¬j.val<(clause u.val).length:=of_decide_eq_false u.property
    change tally _=tally (nameCode (n:=u.val.1.n) (m:=u.val.1.m) (arg ((clause u.val)[j.val]?) b)).val
    rw [List.getElem?_eq_none (Nat.le_of_not_gt miss)];cases b <;>rfl
  · let V:={u:At//yes u=true}
    let v:V→At:=Subtype.val
    let f:=fun u:V=>(clause u.val).map ClausePrefix.Raw.signed
    let i:=fun u:V=>(⟨j.val,by simpa only [f,List.length_map] using of_decide_eq_true u.property⟩:Fin (f u).length)
    let l:=fun u:V=>(clause u.val)[j.val]'(of_decide_eq_true u.property)
    have entry:Computes (src∘v) (fun u=>ClausePrefix.Raw.signed (l u)):=by
      apply (Records.get_ (src∘v) f i (record.second.reindex v) (const (src∘v) j.val)).congr
      intro u;simp only [f,i,List.getElem_map];rfl
    have signed:Computes (src∘v) (fun u=>[if b then (l u).2 else !(l u).2]):=by
      cases b with
      | true=>exact entry.second
      | false=>exact negate entry.second
    have anc:=plus (const (src∘v) 2) (plus (chooseN signed (const (src∘v) 1) (const (src∘v) 0)) (mul (const (src∘v) 2) entry.first))
    apply anc.congr;intro u
    change tally _=tally (nameCode (n:=u.val.1.n) (m:=u.val.1.m) (arg ((clause u.val)[j.val]?) b)).val
    rw [List.getElem?_eq_getElem (of_decide_eq_true u.property)]
    cases b <;>cases h:(l u).2 <;>simp only [l] at h <;>simp [l,arg,lit,nameCode,h,finSumFinEquiv,finProdFinEquiv] <;>rfl

theorem original:Computes raw (fun p=>p.output.raw):=
  compiled data_ (copy raw).computes.first (copy raw).computes.second.first name_

def models (p:Input) (short:∀c∈p.formula,c.length≤3):{x//Holds p.formula x}≃p.output.Models:=
  ExactGate.original p.formula short
theorem live (p:Input):p.output.Live:=ExactGate.live p.data_

end Input
end Paper7.DegreeThreeHamiltonian.ExactSource
#print axioms Paper7.DegreeThreeHamiltonian.ExactSource.Input.original
#print axioms Paper7.DegreeThreeHamiltonian.ExactSource.Input.models

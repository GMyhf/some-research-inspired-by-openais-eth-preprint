import Paper7.GlobalParitySourceSign
import Paper7.AlgebraPermissionExposedBucketEndpoint

/-! Bounded formulas over actual signed occurrences compile to one physical
row program. Each quantified source index is enumerated by the program. -/
namespace Paper7.GlobalParitySourceLogic
open DefinitionalCNF PermissionExposedSourceLocation PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Public Interpreter
open CircuitLanguages.Preparation ResidueVerdict
open scoped Classical
inductive Query:ℕ→Type where
  | pure_ (q:Test d):Query d
  | named (side:Bool) (e x:Term d):Query d
  | sign (e:Term d):Query d
  | not (p:Query d):Query d
  | and (p q:Query d):Query d
  | or (p q:Query d):Query d
  | ex (n:Term d) (p:Query (d+1)):Query d

def Query.holds (F:CNF (Fin n)):{d:ℕ}→Query d→(Fin d→ℕ)→Prop
  | _,.pure_ q,v=>q.holds v
  | _,.named b e x,v=>PermissionExposedNamedEndpoint.AtName F (e.eval v) b (x.eval v)
  | _,.sign e,v=>GlobalParitySourceSign.Positive F (e.eval v)
  | _,.not p,v=>¬p.holds F v
  | _,.and p q,v=>p.holds F v ∧ q.holds F v
  | _,.or p q,v=>p.holds F v ∨ q.holds F v
  | _,.ex t p,v=>∃j<t.eval v,p.holds F (extend v j)

def Query.code:{d:ℕ}→Query d→Layout d→Term d→Family d
  | _,.pure_ q,_,b=>(PermissionBarePublicFormula.formula q).source b
  | _,.named s e x,a,b=>PermissionExposedNamedEndpoint.family s a.ptr a.rows_ a.bytes_ a.end_ a.vars e x b
  | _,.sign e,a,b=>((GlobalParitySourceSign.sign a e).compile a.end_).source b
  | _,.not p,a,b=>PermissionExposedVerdictArray.flip b (p.code a b)
  | _,.and p q,a,b=>both b (p.code a b) (q.code a (next b))
  | _,.or p q,a,b=>PermissionExposedVariableSlots.either b (p.code a b) (q.code a (next b))
  | _,.ex t p,a,b=>any t b (p.code a.up (next b.up))

theorem Query.computed (q:Query d) (F:CNF (Fin n)) (three:∀C∈F,C.length≤3)
    (a:Layout d) (b:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (pre:Ready F a v m) (after_:a.end_.eval v≤b.eval v):
    Works (a.end_.eval v) (q.code a b) b v m (decide (q.holds F v)):=by
  induction q with
  | pure_ q=>exact PermissionExposedRowLocation.checked _ _ _ _ _ (PermissionBarePublicFormula.meaning q v m _) after_
  | named s e x=>
    exact PermissionExposedNamedEndpoint.computed F three m pre.known s a.ptr a.rows_ a.bytes_ a.end_ a.vars e x b v
      pre.ptr pre.rows_ pre.len pre.vars pre.cursors pre.pointers pre.count after_
  | sign e=>
    have law:=(GlobalParitySourceSign.sign a e).compiled a.end_ v m
    exact PermissionExposedRowLocation.checked _ _ _ _ _ (PermissionExposedPackingFormula.equal law (GlobalParitySourceSign.original F three a e v m pre)) after_
  | not p ih=>
    have val:=PermissionExposedVerdictArray.negated _ b _ v m _ (ih a b v pre after_)
    simpa only [Query.code,Query.holds,decide_not] using val
  | and p q hp hq=>
    have nb:a.end_.eval v≤(next b).eval v:=by change _≤b.eval v+1;omega
    have val:=conjunction _ b v m after_ _ _ _ _ (hp a b v pre after_) (hq a (next b) v pre nb)
    have same:(decide (p.holds F v) && decide (q.holds F v))=decide ((p.and q).holds F v):=Bool.eq_iff_iff.mpr (by simp [Query.holds])
    rw [same] at val;exact val
  | or p q hp hq=>
    have nb:a.end_.eval v≤(next b).eval v:=by change _≤b.eval v+1;omega
    have val:=PermissionExposedVariableSlots.disjoined _ b v m after_ _ _ _ _ (hp a b v pre after_) (hq a (next b) v pre nb)
    have same:(decide (p.holds F v) || decide (q.holds F v))=decide ((p.or q).holds F v):=Bool.eq_iff_iff.mpr (by simp [Query.holds])
    rw [same] at val;exact val
  | ex t p ih=>
    let hit:ℕ→Bool:=fun j=>decide (p.holds F (extend v j))
    have step (j:ℕ) (_:j<t.eval v):Works (a.end_.eval v) (p.code a.up (next b.up)) (next b.up) (extend v j) m (hit j):=by
      have z:=ih a.up (next b.up) (extend v j) (lift pre j) (show a.up.end_.eval (extend v j)≤(next b.up).eval (extend v j) by
        change a.end_.up.eval _≤b.up.eval _+1;rw [Term.lifted,Term.lifted];omega)
      simpa only [Layout.up,Term.lifted] using z
    have val:=alternatives _ t b v m after_ _ hit step
    have same:(List.range (t.eval v)).any hit=decide ((ex t p).holds F v):=by
      apply Bool.eq_iff_iff.mpr;simp only [List.any_eq_true,List.mem_range,hit,decide_eq_true_eq,Query.holds]
    rw [same] at val;exact val
#print axioms Query.computed
end Paper7.GlobalParitySourceLogic

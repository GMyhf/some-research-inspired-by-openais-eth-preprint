import Paper7.PermissionBareSelectedField
import Paper7.PermissionBareRecordRelation
import Paper7.PermissionBareSliceExport

/-! The complete field table is a contiguous, fixed-width binary
file. Each field selects exactly one bounded candidate from the same
immutable prefix, and all ordinary code generation and output copying
are charged to the original source length. -/
namespace Paper7.PermissionBareRecordTable
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat Public NativeBinary
open PermissionBareRecordRelation PermissionExposedWriting PermissionExposedWriteLoop
open PermissionBareLayoutContinuation PermissionIndexedFile DefinitionalCNF
open CircuitEncoding.Code CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def limit (base count w:Term d):Term d:=base.plus (count.times w)
def start (base w:Term d):Term (d+1):=base.up.plus (index.times w.up)
def program (p:Rel (d+2)) (count bound w base:Term d):Family d:=
  .each count (PermissionBareSelectedField.program (p.compile base.up.up) bound.up w.up (start base w) (limit base count w).up)

def fields (w:ℕ) (f:ℕ→ℕ) (n:ℕ):=(List.range n).flatMap (fun j=>field w (f j))
theorem field_count (w:ℕ) (f:ℕ→ℕ) (n:ℕ):(fields w f n).length=n*w:=by
  induction n with
  | zero=>simp [fields]
  | succ n ih=>rw [fields,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,field_length]
               change (fields w f n).length+w=_;rw [ih,Nat.succ_mul]

theorem checked_ (p:Rel (d+2)) (count bound w base:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (f:ℕ→ℕ)
    (small:∀i<count.eval v,f i<bound.eval v) (fits:∀i<count.eval v,f i<2^w.eval v)
    (complete:∀i<count.eval v,∀y<bound.eval v,p.holds (extend (extend v i) y) m (base.eval v) ↔ y=f i):
    let C:=(limit base count w).eval v
    Writes C (base.eval v) (fields (w.eval v) f (count.eval v)) m (rows 0 m ((program p count bound w base).rows v)):=by
  let F:=fun j=>field (w.eval v) (f j);let B:=base.eval v;let C:=(limit base count w).eval v
  have top_:C=B+count.eval v*w.eval v:=by change (base.plus (count.times w)).eval v=_;rw [Term.plus,Term.eval,Bin.eval,Term.times_value]
  apply printed count _ v m B B C F le_rfl
  · change B+(fields (w.eval v) f (count.eval v)).length≤C;rw [field_count,top_]
  · intro i hi s keep
    let env:=extend v i
    have addr:(start base w).eval env=B+i*w.eval v:=by
      simp only [start,env,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,index_value];rfl
    have front:(tape F i).length=i*w.eval v:=field_count .. 
    have room:B+i*w.eval v+w.eval v≤C:=by
      rw [top_,Nat.add_assoc,←Nat.succ_mul];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
    have proof (j:ℕ) (hj:j<bound.up.eval env):PermissionExposedPackingFormula.Means
        (p.compile base.up.up) (extend env j) s B (j=f i):=by
      have source:=p.compiled base.up.up (extend env j) m
      have cb:base.up.up.eval (extend env j)=B:=by simp only [env,Term.lifted];rfl
      rw [cb] at source
      have eq:(p.compile base.up.up).value (extend env j) s=(p.compile base.up.up).value (extend env j) m:=
        ((p.compile base.up.up).tree _).congr_mem s m B source.1 keep
      exact ⟨source.1,(congrArg (·=true) eq).to_iff.trans (source.2.trans (complete i hi j (by simpa only [env,Term.lifted] using hj)))⟩
    have one:=PermissionBareSelectedField.written (p.compile base.up.up) bound.up w.up (start base w)
      (limit base count w).up env s B (f i) (by rw [addr];omega) (by rw [addr];simpa only [env,Term.lifted] using room)
      (by simpa only [env,Term.lifted] using small i hi) (by simpa only [env,Term.lifted] using fits i hi) proof
    rw [front];simpa only [env,addr,Term.lifted] using one

end Paper7.PermissionBareRecordTable
#print axioms Paper7.PermissionBareRecordTable.checked_

import Paper7.AlgebraPermissionExposedRecordScan
import Paper7.AlgebraPermissionExposedSourceOrdinal

/-! A row's original physical cursor singles out its incidence
prefix, even when consecutive rows are empty. Its unary arity then
selects exactly one of the four admissible original row lengths. -/
namespace Paper7.PermissionExposedRowLocation
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionIndexedFile
  PermissionExposedSourceOrdinal PermissionExposedSourceLocation PermissionExposedInputCursor
  PermissionExposedPackingFormula PermissionExposedVariableTest PermissionExposedInputFile
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree CircuitLanguages.Preparation ResidueVerdict

def first (B c e:Term d):=(((Term.constant 3).times B).plus (.constant 1)).plus (c.plus (e.times (B.plus (.constant 2))))
theorem first_eval (B c e:Term d) (v:Fin d→ℕ):(first B c e).eval v=3*B.eval v+1+c.eval v+e.eval v*(B.eval v+2):=by
  simp only [first,Term.plus,Term.times_value,Term.eval,Bin.eval];omega

def prefixFlag (B L c e:Term d):Formula d:=
  let s:=first B c e
  .branch (s.minus L) (.constant 0) (.bit (loc L c s)) (.fixed false)

theorem prefix_truth {n:ℕ} (F:CNF (Fin n)) (a:Layout d) (c e:Term d) (v:Fin d→ℕ) (m:ℤ→Bool)
    (h:Ready F a v m) (row:Fin F.length) (cc:c.eval v=row.val):
    Means (prefixFlag a.ptr a.bytes_ c e) v m (a.end_.eval v) (total (F.take row.val)=e.eval v):=by
  let s:=first a.ptr c e
  let L:=a.bytes_.eval v
  have p:s.eval v=3*width n F.length+1+row.val+e.eval v*(width n F.length+2):=by rw [first_eval,h.ptr,cc]
  have id_:s.eval v=start F row.val ↔ total (F.take row.val)=e.eval v:=by
    rw [p];exact eq_comm.trans ((identified F row (e.eval v)).trans eq_comm)
  by_cases bound:s.eval v≤L
  · apply PermissionExposedPackingFormula.if_true _ _ _ _ (by change s.eval v-L=0;omega)
    apply read_
    · rw [located,cc]
      have good:=Cuboid.inside L (F.length+1) 1 (L+1) row.val 0 (s.eval v) (by have:=row.isLt;omega) (by decide) (by omega)
      rw [Nat.one_mul] at good;exact good.trans_le h.cursors
    · rw [located,h.len,cc,h.known.2 _ row.isLt.le _ (bound.trans_eq h.len),decide_eq_true_eq]
      exact id_
  · apply PermissionExposedPackingFormula.if_false _ _ _ _ (by change s.eval v-L≠0;omega)
    apply equal (no ..);constructor
    · intro impossible;exact impossible.elim
    · intro eq
      have origin:=id_.mpr eq
      have allocated:=PermissionExposedInputFile.room F row
      have lim:s.eval v≤L:=by rw [origin];change _≤a.bytes_.eval v;rw [h.len];omega
      exact bound lim

theorem checked {p:Prop} [Decidable p] (f:Formula d) (r:Term d) (N:ℕ) (v:Fin d→ℕ) (m:ℤ→Bool)
    (h:Means f v m N p) (top:N≤r.eval v):Works N (f.source r) r v m (decide p):=by
  have same:f.value v m=decide p:=Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq];exact h.2)
  exact same ▸ ResidueVerdict.formula N f r v m h.1 top

def choose (a:Term d) (F:ℕ→Family d):Family d:=
  .branch a (.constant 0) (F 0) (.branch a (.constant 1) (F 1) (.branch a (.constant 2) (F 2) (F 3)))
theorem chosen (a:Term d) (F:ℕ→Family d) (v:Fin d→ℕ) (j:ℕ) (eq:a.eval v=j) (small:j<4):
    (choose a F).rows v=(F j).rows v:=by
  interval_cases j <;> simp [choose,Family.rows,Term.eval,eq]

def arity (B L c s r flag:Term d):Family d:=choose r (fun j=>(guardF B L c s j).source flag)
theorem arity_test {n:ℕ} (F:CNF (Fin n)) (a:Layout d) (c s r flag:Term d) (v:Fin d→ℕ) (m:ℤ→Bool)
    (h:Ready F a v m) (row:Fin F.length) (cc:c.eval v=row.val) (ss:s.eval v=start F row.val) (small:r.eval v<4) (top:a.end_.eval v≤flag.eval v):
    Works (a.end_.eval v) (arity a.ptr a.bytes_ c s r flag) flag v m (decide (F[row].length=r.eval v)):=by
  have bounded:=PermissionExposedInputFile.room F row
  have fit:s.eval v≤a.bytes_.eval v:=by rw [ss,h.len];omega
  have check:=guarded F m h.known a.ptr a.bytes_ c s v (r.eval v) (a.end_.eval v) row h.ptr h.len cc fit h.cursors
  have exact_:=checked _ flag (a.end_.eval v) v m
    (equal check (show (s.eval v=start F row.val∧r.eval v=F[row].length) ↔ F[row].length=r.eval v from by simp only [ss,true_and,eq_self];exact eq_comm)) top
  intro mem save
  unfold arity;rw [chosen r _ v _ rfl small]
  exact exact_ mem save

theorem take_le {V:Type} (F:CNF V) (c:ℕ):total (F.take c)≤total F:=by
  have eq:total (F.take c)+total (F.drop c)=total F:=by simp only [total,←List.sum_append,←List.map_append,List.take_append_drop]
  omega

#print axioms prefix_truth
#print axioms arity_test
end Paper7.PermissionExposedRowLocation

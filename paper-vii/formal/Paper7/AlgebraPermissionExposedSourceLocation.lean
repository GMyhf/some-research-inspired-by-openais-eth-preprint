import Paper7.AlgebraPermissionExposedPhysicalLiteral
import Paper7.AlgebraPermissionExposedAutomaticLayout

/-! The compact identifier and row printers share the same measured
source layout. Its cursor table, rank table, and complete source bytes
are direct consequences of the original-file preprocessing program. -/
namespace Paper7.PermissionExposedSourceLocation
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedVariableTest PermissionExposedShiftMachine
  PermissionExposedCompactRank PermissionExposedRankRun PermissionExposedSourceFlags
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree
open scoped Classical

structure Layout (d:ℕ) where
  ptr:Term d
  rows_:Term d
  bytes_:Term d
  vars:Term d
  ranks:Term d
  end_:Term d

def Layout.up (a:Layout d):Layout (d+1):=⟨a.ptr.up,a.rows_.up,a.bytes_.up,a.vars.up,a.ranks.up,a.end_.up⟩
structure Ready {n:ℕ} (F:CNF (Fin n)) (a:Layout d) (v:Fin d→ℕ) (m:ℤ→Bool):Prop where
  known : Known F m
  ptr : a.ptr.eval v=width n F.length
  rows_ : a.rows_.eval v=F.length
  len : a.bytes_.eval v=(PermissionIndexedFile.write F).length
  vars : a.vars.eval v=n
  ranks : ∀x≤n,∀r≤n,m (spot (a.ranks.eval v) (n+1) x r)=decide (r=rank (live F) x)
  bank : a.ranks.eval v+(n+1)*(n+1)≤a.end_.eval v
  cursors : a.bytes_.eval v+(F.length+1)*(a.bytes_.eval v+1)≤a.end_.eval v
  pointers : a.bytes_.eval v+4+3*(a.ptr.eval v+1)+1+a.ptr.eval v≤a.end_.eval v
  count : n≤a.end_.eval v

theorem lift {n:ℕ} {F:CNF (Fin n)} {a:Layout d} {v:Fin d→ℕ} {m:ℤ→Bool} (h:Ready F a v m) (j:ℕ):
    Ready F a.up (extend v j) m:=by
  exact ⟨h.known,(Term.lifted ..).trans h.ptr,(Term.lifted ..).trans h.rows_,(Term.lifted ..).trans h.len,
    (Term.lifted ..).trans h.vars,by simpa only [Layout.up,Term.lifted] using h.ranks,
    by simpa only [Layout.up,Term.lifted] using h.bank,by simpa only [Layout.up,Term.lifted] using h.cursors,
    by simpa only [Layout.up,Term.lifted] using h.pointers,by simpa only [Layout.up,Term.lifted] using h.count⟩

theorem retained {n:ℕ} {F:CNF (Fin n)} {a:Layout d} {v:Fin d→ℕ} {m new_:ℤ→Bool} (h:Ready F a v m)
    (save:agree (a.end_.eval v) new_ m):Ready F a v new_:=by
  refine ⟨PermissionExposedMeasuredLayout.known_below F m new_ h.known _ (h.len ▸ h.cursors) save,
    h.ptr,h.rows_,h.len,h.vars,?_,h.bank,h.cursors,h.pointers,h.count⟩
  intro x hx r hr
  have bound:=Cuboid.inside (a.ranks.eval v) (n+1) 1 (n+1) x 0 r (by omega) (by decide) (by omega)
  rw [Nat.one_mul] at bound
  exact (save _ (bound.trans_le h.bank)).trans (h.ranks x hx r hr)

def original:Layout 4:=⟨B,M,L,X,gridA,gridA.plus (wide.times wide)⟩

theorem from_file {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (v:Fin 4→ℕ)
    (dims:v 0=width n F.length∧v 1=F.length∧v 2=(PermissionIndexedFile.write F).length∧v 3=n):
    Ready F original v (rows 0 (NativeBinary.memory (PermissionIndexedFile.write F)) (program.rows v)):=by
  obtain ⟨known,ranks⟩:=PermissionExposedRankState.original F three v dims
  have w:wide.eval v=n+1:=by change v 3+1=_;rw [dims.2.2.2]
  have end_:original.end_.eval v=gridA.eval v+(n+1)*(n+1):=by change gridA.eval v+(wide.times wide).eval v=_;rw [Term.times_value,w]
  have enough:limit.eval v≤gridA.eval v:=by
    change limit.eval v≤limit.eval v+1+v 3+1+(v 3+1)+v 3;omega
  have fence:=limit_value v
  have nm:=dims.2.1;have vn:=dims.2.2.2
  have low:limit.eval v≤original.end_.eval v:=enough.trans (end_ ▸ Nat.le_add_right ..)
  refine ⟨known,dims.1,nm,dims.2.2.1,vn,ranks,end_.ge,?_,?_,?_⟩
  · change v 2+(F.length+1)*(v 2+1)≤_;rw [←nm];omega
  · change v 2+4+3*(v 0+1)+1+v 0≤_;omega
  · omega

#print axioms from_file
end Paper7.PermissionExposedSourceLocation

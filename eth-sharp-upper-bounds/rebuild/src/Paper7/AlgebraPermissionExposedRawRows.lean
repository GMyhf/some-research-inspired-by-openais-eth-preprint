import Paper7.AlgebraPermissionExposedRawPacking
import Paper7.AlgebraPermissionExposedOccurrenceCounter

/-! A single source program builds all row cursors from the real
compact signed file, recovers its chronological occurrence count from
its byte length, computes all endpoint residues and fills the actual
first-fit table. The two allocator dimensions are public parameters. -/
set_option maxHeartbeats 1500000
namespace Paper7.PermissionExposedRawRows
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedVariableTest PermissionExposedFirstFit
  PermissionExposedBucketEndpoint PermissionExposedPackingBits PermissionDiagonalOrder
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages.Preparation
open scoped Matrix Classical

def B:Term 6:=.var 0
def M:Term 6:=.var 1
def L:Term 6:=.var 2
def X:Term 6:=.var 3
def Q:Term 6:=.var 4
def R:Term 6:=.var 5
def limit:Term 6:=(L.plus ((ResidueVerdict.next M).times (ResidueVerdict.next L))).plus ((((Term.constant 4).times B).plus X).plus (.constant 10))
def cursorArgs:Fin 3→Term 6:=![B,M,L]
def cursor:Family 6:=Family.Window.place PermissionExposedCursorRun.family cursorArgs (.constant 0)
def core:Family 7:=PermissionExposedRawPacking.family B.up M.up L.up limit.up X.up (ResidueSlices.index 6) Q.up R.up
def program:Family 6:=.seq cursor (PermissionExposedOccurrenceCounter.select_ B M L core)
def dim {n:ℕ} (F:CNF (Fin n)) (q r:ℕ):Fin 6→ℕ:=![width n F.length,F.length,(write F).length,n,q,r]
def start {n:ℕ} (F:CNF (Fin n)) (q r:ℕ):=limit.eval (dim F q r)
theorem fence (v:Fin 6→ℕ):limit.eval v=v 2+(v 1+1)*(v 2+1)+(4*v 0+v 3+10):=by
  simp only [limit,L,M,B,X,ResidueVerdict.next,Term.plus,Term.times_value,Term.eval,Bin.eval]

theorem known {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (q r:ℕ):
    Known F (rows 0 (NativeBinary.memory (write F)) (cursor.rows (dim F q r))):=by
  let v:=dim F q r;let m:=NativeBinary.memory (write F);let a:=Family.Window.args cursorArgs v
  have dims:a 0=width n F.length ∧ a 1=F.length ∧ a 2=(write F).length:=⟨rfl,rfl,rfl⟩
  have eq:=Family.Window.run_exact PermissionExposedCursorRun.family cursorArgs (.constant 0) v m m
    (fun i=>by change m (0+i:ℕ)=m i;rw [Nat.zero_add])
  have c:=PermissionExposedCursorRun.computed F three a dims
  have same (i:ℕ):(rows 0 m (cursor.rows v)) i=(rows 0 m (PermissionExposedCursorRun.family.rows a)) i:=by
    simpa only [Term.eval,Nat.zero_add] using eq.1 i
  exact ⟨fun i hi=>((same i).trans (c.2 i hi)).symm,fun j hj t ht=>(same _).trans (c.1 j hj t ht)⟩

theorem from_file {n q:ℕ} [NeZero q] (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (r:ℕ) (reserve:2≤r)
    (space:∀i<total F,∃u,fits r (state r (endpoint (q:=q) F) i) (endpoint (q:=q) F i) u):
    let base:=start F q r;let k:=total F;let es:=endpoint (q:=q) F
    let out:=rows 0 (NativeBinary.memory (write F)) (program.rows (dim F q r))
    (∀i<k,∀s<q+2,∀c:Fin q,∀t<r,out (base+place (2*k*q) q r i s c.val t:ℕ)=values r es i s c.val t) ∧
    (∀i<k,∀c:Fin q,∀a:Bool,out (base+data 0 q i a.toNat c.val:ℕ)=decide (c=PermissionExposedFirstFit.owner (es i) a)):=by
  let v:=dim F q r;let w:=extend v (total F)
  let raw:=rows 0 (NativeBinary.memory (write F)) (cursor.rows v)
  have exists_:=known F three q r
  have bv:B.up.eval w=width n F.length:=Term.lifted ..
  have mv:M.up.eval w=F.length:=Term.lifted ..
  have lv:L.up.eval w=(write F).length:=Term.lifted ..
  have xv:X.up.eval w=n:=Term.lifted ..
  have qv:Q.up.eval w=q:=Term.lifted ..
  have rv:R.up.eval w=r:=Term.lifted ..
  have hv:(ResidueSlices.index 6).eval w=total F:=by simp only [w,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  have nv:limit.up.eval w=start F q r:=Term.lifted ..
  have size_:start F q r=(write F).length+(F.length+1)*((write F).length+1)+(4*width n F.length+n+10):=fence v
  have done_:=PermissionExposedRawPacking.computed F three raw exists_ B.up M.up L.up limit.up X.up (ResidueSlices.index 6) Q.up R.up w
    bv mv lv xv hv qv (by rw [lv,nv,size_];omega) (by rw [bv,lv,nv,size_];omega)
    (by rw [nv,size_];omega) (rv.symm ▸ reserve) (rv.symm ▸ space)
  have selected:=PermissionExposedOccurrenceCounter.picked F B M L core v rfl rfl rfl
  rw [measured] at selected
  have pass:rows 0 (NativeBinary.memory (write F)) (program.rows (dim F q r))=rows 0 raw (core.rows w):=by
    change rows 0 (NativeBinary.memory (write F)) (program.rows v)=_
    rw [program,Family.rows,rows_append,selected]
  dsimp only;rw [pass]
  exact ⟨done_.1,done_.2.1⟩

#print axioms known
#print axioms from_file
end Paper7.PermissionExposedRawRows

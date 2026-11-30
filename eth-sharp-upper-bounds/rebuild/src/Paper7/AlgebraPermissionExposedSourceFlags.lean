import Paper7.AlgebraPermissionExposedEmptyScan
import Paper7.AlgebraPermissionExposedVerdictArray
import Paper7.AlgebraPermissionExposedCountShift
import Paper7.WordMultiTapeFamilyWindow
import Mathlib.Data.Fin.VecNotation

/-! A single program consumes the original clause file and all its
declared variables. It returns the true empty-clause bit and the
individual unused-variable bits, in declaration order. -/
namespace Paper7.PermissionExposedSourceFlags
open DefinitionalCNF PermissionIndexedFile PermissionExposedInputFile PermissionExposedInputCursor
  PermissionExposedVariableTest PermissionExposedVerdictArray CNFCloning
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages.Preparation ResidueVerdict
open scoped Matrix Classical

def B:Term 4:=.var 0
def M:Term 4:=.var 1
def L:Term 4:=.var 2
def X:Term 4:=.var 3
def args:Fin 3→Term 4:=![B,M,L]
def cursor:Family 4:=Family.Window.place PermissionExposedCursorRun.family args (.constant 0)
def limit:Term 4:=(L.plus ((next M).times (next L))).plus ((((Term.constant 4).times B).plus X).plus (.constant 10))
def empty:Family 4:=PermissionExposedEmptyScan.family B M L limit
def flags:Term 4:=next limit
def test:Family 5:=flip (nth flags) (PermissionExposedSourceScan.declared B.up M.up L.up limit.up (ResidueSlices.index 4) (nth flags))
def family:Family 4:=.seq cursor (.seq empty (.each X test))

theorem limit_value (v:Fin 4→ℕ):limit.eval v=v 2+(v 1+1)*(v 2+1)+(4*v 0+v 3+10):=by
  simp only [limit,L,M,B,X,ResidueVerdict.next,Term.plus,Term.times_value,Term.eval,Bin.eval]

theorem from_source {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (v:Fin 4→ℕ)
    (dims:v 0=width n F.length ∧ v 1=F.length ∧ v 2=(write F).length ∧ v 3=n):
    let m:=NativeBinary.memory (write F)
    let out:=rows 0 m (cursor.rows v)
    Known F out:=by
  obtain ⟨bb,mm,ll,_⟩:=dims
  let a:=Family.Window.args args v
  have as_:a 0=width n F.length ∧ a 1=F.length ∧ a 2=(write F).length:=⟨bb,mm,ll⟩
  let m:=NativeBinary.memory (write F)
  have change_:=Family.Window.run_exact PermissionExposedCursorRun.family args (.constant 0) v m m
    (fun i=>by change m (0+i:ℕ)=m i;rw [Nat.zero_add])
  have cc:=PermissionExposedCursorRun.computed F three a as_
  have same (i:ℕ):(rows 0 m (cursor.rows v)) i=(rows 0 m (PermissionExposedCursorRun.family.rows a)) i:=by
    simpa only [Term.eval,Nat.zero_add] using change_.1 i
  exact ⟨fun i hi=>((same _).trans (cc.2 _ hi)).symm,fun c hc s hs=>(same _).trans (cc.1 c hc s hs)⟩

theorem computed {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (v:Fin 4→ℕ)
    (dims:v 0=width n F.length ∧ v 1=F.length ∧ v 2=(write F).length ∧ v 3=n):
    let m:=NativeBinary.memory (write F);let out:=rows 0 m (family.rows v)
    out (limit.eval v)=decide ([]∈F) ∧
    (∀i<n,out (flags.eval v+i:ℕ)=PermissionExposedCountShift.unused F i) ∧
    agree (write F).length out m:=by
  obtain ⟨bb,mm,ll,nn⟩:=dims
  let m:=NativeBinary.memory (write F);let raw:=rows 0 m (cursor.rows v)
  have known:=from_source F three v ⟨bb,mm,ll,nn⟩
  let N:=limit.eval v
  have bound:=limit_value v
  change N=_ at bound
  have cap:L.eval v+(F.length+1)*(L.eval v+1)≤N:=by change v 2+(F.length+1)*(v 2+1)≤N;rw [←mm];omega
  have room:L.eval v+4+3*(B.eval v+1)+1+B.eval v≤N:=by change v 2+4+3*(v 0+1)+1+v 0≤N;omega
  have nmax:n≤N:=by omega
  have ee:=PermissionExposedEmptyScan.computed F raw known B M L limit limit v bb mm ll cap le_rfl
  let first_:=rows 0 raw (empty.rows v)
  obtain ⟨bad,save⟩:=ee raw (fun _ _=>rfl)
  have fits:N≤flags.eval v:=by change N≤N+1;omega
  have old:agree N first_ raw:=fun j hj=>save j hj
  let target:=PermissionExposedCountShift.unused F
  have each_:∀i<X.eval v,Works N test (nth flags) (extend v i) raw (target i):=by
    intro i hi
    let a:Fin n:=⟨i,hi.trans_eq nn⟩
    let e:=extend v i
    have zz:(ResidueSlices.index 4).eval e=i:=by simp only [e,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
    have nv:limit.up.eval e=N:=Term.lifted ..
    have after:limit.up.eval e≤(nth flags).eval e:=by rw [nv,nth_value];omega
    have h:=PermissionExposedSourceScan.computed F three raw known B.up M.up L.up limit.up (ResidueSlices.index 4) (nth flags) e a
      ((Term.lifted ..).trans bb) ((Term.lifted ..).trans mm) ((Term.lifted ..).trans ll) zz
      (by rwa [Term.lifted,nv]) (by rwa [Term.lifted,Term.lifted,nv]) (by rw [zz,nv];exact (hi.trans_eq nn).le.trans nmax) after
    rw [nv] at h
    have q:=negated N (nth flags) _ e raw _ h
    have eq:(!(decide (a∈Set.range (owner F))))=target i:=by
      dsimp only [target,PermissionExposedCountShift.unused];rw [dif_pos a.isLt]
      by_cases yes:a∈Set.range (owner F) <;> simp [a,yes]
    exact eq ▸ q
  obtain ⟨bits,keep⟩:=PermissionExposedVerdictArray.computed N X flags test v raw target fits each_ first_ old
  simp only [family,Family.rows,rows_append]
  constructor
  · exact (keep _ (show N<N+1 by omega)).trans bad
  constructor
  · intro i hi;exact bits i (hi.trans_eq nn.symm)
  · intro i hi
    have li:i<N:=by change i<(write F).length at hi;rw [←ll] at hi;omega
    exact (keep i (by omega)).trans ((save i li).trans (known.1 i hi).symm)

#print axioms computed
end Paper7.PermissionExposedSourceFlags

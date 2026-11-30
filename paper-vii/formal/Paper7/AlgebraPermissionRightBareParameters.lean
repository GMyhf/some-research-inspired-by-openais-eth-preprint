import Paper7.AlgebraPermissionRightDyadicSelect
import Paper7.AlgebraPermissionExposedOccurrenceCounter
import Paper7.PermissionBareHeaderProgram

/-! Recover the compact file header, true number of literal records,
and the original right-endpoint scale, in this order, from the bare
signed CNF. A successor reads the initial payload without replacement. -/
namespace Paper7.PermissionRightBareParameters
open SourceSeats DefinitionalCNF CNFCloning PermissionIndexedFile
open PermissionUniversalSchedule WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter BooleanTree NativeBinary
open NativeFamilyBounds
def ptr:Term 4:=.var 0
def m_:Term 4:=.var 1
def bytes:Term 4:=.var 2
def n_:Term 4:=.var 3
def floor_:Term 5:=(Term.constant 32).times ((((n_.plus m_).up).plus ((Term.constant 2).times index)).plus (.constant 2))
def lift4 (u:Term 1):Term 4:=Family.Window.term (fun _=>bytes) u
def lift6 (u:Term 1):Term 6:=(lift4 u).up.up
def stage (P:Family 6) (keep:Term 1):Family 4:=
  PermissionExposedOccurrenceCounter.select_ ptr m_ bytes (PermissionRightDyadicSelect.program P floor_ (lift4 keep).up)
def bare (P:Family 6) (keep:Term 1):Family 1:=
  PermissionBareHeader.program (stage P keep) PermissionBareHeader.lengthTerm keep
def one {n:ℕ} (F:CNF (Fin n)):Fin 1→ℕ:=fun _=>(write F).length
def occ {n:ℕ} (F:CNF (Fin n)):=Fintype.card (Position F)
def half {n:ℕ} (F:CNF (Fin n)):=2^(depth (n+F.length) (occ F)-1)
def env {n:ℕ} (F:CNF (Fin n)):Fin 6→ℕ:=extend (extend (PermissionBareHeader.dims F) (occ F)) (half F)

theorem lifted4 {n:ℕ} (F:CNF (Fin n)) (u:Term 1):(lift4 u).eval (PermissionBareHeader.dims F)=u.eval (one F):=by
  rw [lift4,Family.Window.term_value];rfl
theorem lifted {n:ℕ} (F:CNF (Fin n)) (u:Term 1):(lift6 u).eval (env F)=u.eval (one F):=by
  rw [lift6,env,Term.lifted,Term.lifted,lifted4]
theorem raw {n:ℕ} (F:CNF (Fin n)) (nfit:n≤(write F).length) (P:Family 6) (keep:Term 1):
    agree (keep.eval (one F)) (rows 0 (memory (write F)) ((bare P keep).rows (one F)))
      (rows 0 (memory (write F)) (P.rows (env F))):=by
  let v:=PermissionBareHeader.dims F;let e:=extend v (occ F);let m:=memory (write F)
  have header:=PermissionBareHeader.from_bytes F (stage P keep) PermissionBareHeader.lengthTerm keep (one F) rfl nfit (PermissionBareHeader.limits F).2
  have number:=PermissionExposedOccurrenceCounter.picked F ptr m_ bytes (PermissionRightDyadicSelect.program P floor_ (lift4 keep).up) v rfl rfl rfl
  have g:floor_.eval e=32*input (n+F.length) (occ F):=by
    simp only [floor_,Term.times_value,Term.plus,Term.eval,Bin.eval,e,Term.lifted,index_value];rfl
  have scale:=PermissionRightDyadicSelect.half_fit (n+F.length) (occ F)
  have cpu:=PermissionRightDyadicSelect.selected P floor_ (lift4 keep).up e m (depth (n+F.length) (occ F)-1) (g ▸ scale.1) (g ▸ scale.2)
  intro i hi;refine (header i hi).trans ?_
  change rows 0 m ((stage P keep).rows v) i=_
  rw [stage,number];exact cpu i (by rw [Term.lifted,lifted4];exact hi.le)

def maxInput:Term 1:=(Term.constant 256).times (PermissionBareHeader.lengthTerm.plus (.constant 1))
def budget (t:Term 6):Term 1:=feeTerm maxInput (termFee t)
theorem enough {n:ℕ} (F:CNF (Fin n)) (nfit:n≤(write F).length) (T:Term 6):
    T.eval (env F)≤(budget T).eval (one F):=by
  let X:=(write F).length
  have limit:=PermissionBareHeader.limits F
  have hfit:occ F≤X:=by
    have eq:=(PermissionExposedSourceOrdinal.total_from_file F (occ F)).mpr rfl
    have low:=Nat.le_mul_of_pos_right (occ F) (by omega:0<width n F.length+2)
    change _≤(write F).length;omega
  have ffit:half F<256*(X+1):=by
    have up:=(PermissionRightDyadicSelect.half_fit (n+F.length) (occ F)).2
    unfold input at up;change 2^_ < _;omega
  rw [budget,fee_term];apply term_bound
  intro i
  simp only [maxInput,Term.times_value,Term.plus,Term.eval,Bin.eval,PermissionBareHeader.lengthTerm,one]
  change env F i≤256*(X+1)
  fin_cases i
  · change width n F.length≤_;omega
  · change F.length≤_;omega
  · change X≤_;omega
  · change n≤_;omega
  · change occ F≤_;omega
  · exact ffit.le

#print axioms raw
#print axioms enough
end Paper7.PermissionRightBareParameters

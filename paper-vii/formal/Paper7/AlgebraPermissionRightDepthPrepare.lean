import Paper7.AlgebraPermissionRightBareParameters
import Paper7.AlgebraPermissionExposedWidthRun
import Paper7.AlgebraPermissionExposedSourceLocation

/-! Recover the right-endpoint logarithm from the same byte file, after
building the signed source's cursor and occurrence table. -/
namespace Paper7.PermissionRightDepthPrepare
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat NativeBinary BooleanTree
open PermissionIndexedFile PermissionRightBareParameters PermissionExposedSourceLocation NativeFamilyBounds DefinitionalCNF
open PermissionUniversalSchedule

def source:Layout 6:=PermissionExposedSourceLocation.original.up.up
def select (i:Fin 4):Term 6:=(Term.var i).up.up
def ranker:Family 6:=Family.Window.place PermissionExposedRankRun.program select (.constant 0)
def sizeArg:Term 6:=(Term.constant 64).times
  (((((Term.var 3).plus (.var 1)).plus ((Term.constant 2).times (.var 4)))).plus (.constant 2))
def before:Family 6:=.seq ranker (PermissionExposedWidthRun.prepare source.end_ sizeArg)
def program (P:Family 7) (live:Term 6):Family 6:=.seq ranker (PermissionExposedWidthRun.program P source.end_ sizeArg live)
def depth_ {n:ℕ} (F:CNF (Fin n)):=depth (n+F.length) (occ F)
def full {n:ℕ} (F:CNF (Fin n)):=extend (env F) (depth_ F)
def initial {n:ℕ} (F:CNF (Fin n)):=rows 0 (memory (write F)) (before.rows (env F))
variable {n:ℕ} (F:CNF (Fin n))
theorem args:Family.Window.args select (env F)=PermissionBareHeader.dims F:=by
  funext i;simp only [Family.Window.args,select,env,Term.lifted,Term.eval]
theorem value:sizeArg.eval (env F)=64*input (n+F.length) (occ F):=by
  rw [sizeArg,Term.times_value];rfl
theorem pos:0<sizeArg.eval (env F):=by rw [value];unfold input;omega

theorem selected (P:Family 7) (live:Term 6):
    agree (live.eval (env F)+1) (rows 0 (memory (write F)) ((program P live).rows (env F)))
      (rows 0 (initial F) (P.rows (full F))):=by
  let v:=env F;let m:=rows 0 (memory (write F)) (ranker.rows v)
  have h:=PermissionExposedWidthRun.run P source.end_ sizeArg live v m (pos F)
  have d:Nat.clog 2 (sizeArg.eval v)=depth_ F:=by rw [value];rfl
  simpa only [program,initial,before,Family.rows,rows_append,v,full,←d,m] using h.2

theorem ready (three:∀C∈F,C.length≤3):Ready F source.up (full F) (initial F):=by
  let v:=env F;let raw:=memory (write F);let m:=rows 0 raw (ranker.rows v)
  let t:=PermissionBareHeader.dims F
  have real:=from_file F three t ⟨rfl,rfl,rfl,rfl⟩
  have old:=lift (lift real (occ F)) (half F)
  have run:=Family.Window.run_exact PermissionExposedRankRun.program select (.constant 0) v raw raw
    (fun i=>by change raw (0+i:ℕ)=raw i;rw [Nat.zero_add])
  have match_:agree (source.end_.eval v) m (rows 0 raw (PermissionExposedRankRun.program.rows t)):=by
    intro i _;have e:=run.1 i;rw [args F] at e;simpa only [Term.eval,Nat.zero_add] using e
  have rank_:Ready F source v m:=retained old match_
  have pre:=PermissionExposedWidthRun.run (.empty:Family 7) source.end_ sizeArg (.constant 0) v m (pos F)
  apply lift (j:=depth_ F)
  apply retained rank_
  simpa only [initial,before,Family.rows,rows_append,m,v,raw] using pre.1

def lift7 (x:Term 1):Term 7:=(lift6 x).up
def budget7 (T:Term 7):Term 1:=feeTerm maxInput (termFee T)
theorem lifted7 (x:Term 1):(lift7 x).eval (full F)=x.eval (one F):=by rw [lift7,full,Term.lifted,lifted]
theorem enough7 (small:n≤(write F).length) (T:Term 7):T.eval (full F)≤(budget7 T).eval (one F):=by
  rw [budget7,fee_term];apply term_bound
  intro i;refine Fin.lastCases ?_ (fun j=>?_) i
  · change depth_ F≤maxInput.eval (one F)
    have low:depth_ F≤2^(depth_ F-1):=by
      have pos_:0<depth_ F:=(sizes (n+F.length) (occ F)).1
      have bound:depth_ F-1<2^(depth_ F-1):=Nat.lt_two_pow_self
      omega
    have cap:=enough F small (.var (Fin.last 5))
    have slot:((Term.var (Fin.last 5)):Term 6).eval (env F)=half F:=rfl
    rw [slot] at cap
    exact low.trans cap
  · change extend (env F) (depth_ F) j.castSucc≤_
    rw [extend,Fin.lastCases_castSucc]
    exact enough F small (.var j)

#print axioms ready
#print axioms selected
#print axioms enough7
end Paper7.PermissionRightDepthPrepare

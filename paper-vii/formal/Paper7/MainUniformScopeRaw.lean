import Paper7.MainUniformScopeDesign
import Paper7.MainUniformPublicPower

/-! Raw incidence-file interface. Its rows give the true variable and
factor of each separately indexed occurrence. The random-word pool,
integer normalizations and dimensions of the comparison tables are
computed from these fields. -/
noncomputable section
namespace Paper7.MainUniform.Scope
open NativeDfsControl NativeDfsControl.Files Numbers Labels
open MainLayout

structure Input extends Source where
  room : toSource.words≤I

namespace Input
def dims (c:Input):Fin 7→ℕ:=![c.V,c.F,c.I,c.Q,c.r,c.b,c.w]
def vars (c:Input):Word:=bank c.V c.I (expand (fun i=>(c.var i).val))
def facs (c:Input):Word:=bank c.F c.I (expand (fun i=>(c.fac i).val))
def file (c:Input):Word:=pair (tuple c.dims) (pair c.vars c.facs)

variable {α:Type} (s:α→Word) (C:α→Input) (actual:Computes s (fun p=>(C p).file))
include actual

theorem arg (j:Fin 7):N s (fun p=>(C p).dims j):=actual.first.then_ (tuple_field _ j).computes
theorem words_:N s (fun p=>(C p).words):=PublicPower.from_ s _ _ _ (fun p=>(C p).groups) (fun p=>(C p).nodes)
  (fun p=>(C p).room) (arg s C actual 4) (arg s C actual 3) (arg s C actual 2)
theorem incidences:N s (fun p=>(C p).I*(C p).I):=mul (arg s C actual 2) (arg s C actual 2)
theorem grid:N s (fun p=>(C p).V*(C p).V):=mul (arg s C actual 0) (arg s C actual 0)
theorem amount:N s (fun p=>(C p).vis):=plus (incidences s C actual) (mul (arg s C actual 3) (grid s C actual))
theorem azi:N s (fun p=>(C p).inc):=mul (arg s C actual 2) (plus (arg s C actual 5) (arg s C actual 6))
theorem azg:N s (fun p=>(C p).grp):=mul (arg s C actual 3) (arg s C actual 0)
theorem cap:N s (fun p=>(C p).bound):=by
  let a:=azi s C actual;let b:=azg s C actual
  apply (chooseN (lt_ a b) b a).congr;intro q;dsimp only
  by_cases yes:(C q).inc<(C q).grp
  · simp only [Source.bound,yes,decide_true,if_true,Nat.max_eq_right yes.le]
  · simp only [Source.bound,yes,decide_false,Bool.false_eq_true,if_false,Nat.max_eq_left (Nat.le_of_not_gt yes)]

theorem var_ (i:(x:α)→Fin (C x).I) (idx:N s (fun x=>(i x).val)):
    N s (fun x=>((C x).var (i x)).val):=by
  let f:=fun x=>expand (fun j=>((C x).var j).val)
  have hit (x:α):f x (i x).val=((C x).var (i x)).val:=expanded _ _
  apply (read _ _ _ f (fun x=>(i x).isLt) (fun x=>(hit x).le.trans ((C x).var (i x)).isLt.le)
    (arg s C actual 0) idx actual.second.first).congr
  exact fun x=>congrArg tally (hit x)

theorem fac_ (i:(x:α)→Fin (C x).I) (idx:N s (fun x=>(i x).val)):
    N s (fun x=>((C x).fac (i x)).val):=by
  let f:=fun x=>expand (fun j=>((C x).fac j).val)
  have hit (x:α):f x (i x).val=((C x).fac (i x)).val:=expanded _ _
  apply (read _ _ _ f (fun x=>(i x).isLt) (fun x=>(hit x).le.trans ((C x).fac (i x)).isLt.le)
    (arg s C actual 1) idx actual.second.second).congr
  exact fun x=>congrArg tally (hit x)

theorem digit_ (t:(x:α)→Fin (C x).Q) (v:(x:α)→Fin (C x).words)
    (time:N s (fun x=>(t x).val)) (word:N s (fun x=>(v x).val)):
    N s (fun x=>((C x).digit (v x) (t x)).val):=by
  have pow_:N s (fun x=>(C x).r^((t x).val+1)):=PublicPower.from_ s _ _ _ (fun x=>(C x).groups)
    (fun x=>Nat.succ_pos _) (fun x=>(Nat.pow_le_pow_right (C x).groups (t x).isLt).trans (C x).room)
    (arg s C actual 4) (plus time (const s 1)) (arg s C actual 2)
  have base:=arg s C actual 4
  have pw:N s (fun x=>(C x).r^(t x).val):=(quot pow_ base (fun x=>(C x).groups)).congr (fun x=>by
    dsimp only;change tally (((C x).r^((t x).val+1))/(C x).r)=_
    rw [pow_succ,Nat.mul_div_cancel _ (C x).groups])
  exact rem_ (quot word pw (fun x=>Nat.pow_pos (C x).groups)) base (fun x=>(C x).groups)
end Input
end Paper7.MainUniform.Scope
#print axioms Paper7.MainUniform.Scope.Input.var_
#print axioms Paper7.MainUniform.Scope.Input.digit_

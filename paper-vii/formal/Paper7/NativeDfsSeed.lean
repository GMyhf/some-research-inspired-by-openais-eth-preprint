import Paper7.NativeDfsReadLimit
import Paper7.NativeDfsRectangle
import Paper7.NativeDfsBankMachine

/-! The printed-weight DFS starts with empty working RAM. Its first
real pass constructs the weight rows and the initial frame from the
three public dimensions; its later passes execute the ordinary stack
transition without an externally initialized register bank. -/
namespace Paper7.NativeDfsBudget.Seed
open Bank Micro Rectangle Hardware NativeDfsControl WordSimulation.MultiTape CounterCode.Stmt.Emitter
  Interpreter Flat BooleanTree PermissionBareRecordRelation

def radix (C n m:ℕ):ℕ:=C*n+n+m+4
def input (C n m:ℕ):Fin 3→ℕ:=![C,n,m]
def D:Term 3:=(Term.var 0).times (.var 1)
def Q:Term 3:=((D.plus (.var 1)).plus (.var 2)).plus (.constant 4)
def N:Term 3:=R Q Q
theorem D_eq (C n m:ℕ):D.eval (input C n m)=C*n:=by rw [D,Term.times_value];rfl
theorem Q_eq (C n m:ℕ):Q.eval (input C n m)=radix C n m:=by
  simp only [Q,Term.plus,Term.eval,Bin.eval,D_eq];rfl
theorem N_eq (C n m:ℕ):N.eval (input C n m)=size (radix C n m):=by
  rw [N,R_value,Q_eq];rfl

def weightBits (C n q a:Term k):Rel k:=
  let c:Term (k+1):=.var (Fin.last k);let j:Term (k+2):=.var (Fin.last (k+1))
  .ex C (.ex n.up (eqv a.up.up (W q.up.up (j.plus (n.up.up.times c.up)) (one j))))

theorem weightMeaning (C n q a:Term k) (v:Fin k→ℕ) (ram:ℤ→Bool) (L:ℕ):
    (weightBits C n q a).holds v ram L ↔
      data (q.eval v) (weights (C.eval v) (n.eval v)) (a.eval v):=by
  rw [Rectangle.stored]
  simp only [weightBits,Rel.holds,eqv_value,W_value,Micro.one,Term.plus,Term.times_value,Term.eval,Bin.eval,
    Term.lifted,extend,Fin.lastCases_last]

def initial (C n m q a:Term k):Rel k:=
  .or (eqv a (.constant 1)) (.or (weightBits C n q a) (cells q (.constant 0) n m (.constant 0) a))
theorem initialMeaning (C n m q a:Term k) (v:Fin k→ℕ) (ram:ℤ→Bool) (L:ℕ):
    (initial C n m q a).holds v ram L ↔
      image (q.eval v) (weights (C.eval v) (n.eval v)) (pushRoot (n.eval v) (m.eval v)) (a.eval v):=by
  simp only [initial,Rel.holds,eqv_value,weightMeaning,cells_value,Term.eval,
    image,pushRoot,frames,List.length_cons,List.length_nil,or_false]

def renamed (d q a:Term k):Rel k:=rule.pull ![d,q,a]
theorem renamedMeaning (d q a:Term k) (v:Fin k→ℕ) (ram:ℤ→Bool) (L:ℕ):
    (renamed d q a).holds v ram L ↔ transition (q.eval v) (d.eval v) (readAt L ram) (a.eval v):=by
  have params:Family.Window.args ![d,q,a] v=extend (env (d.eval v) (q.eval v)) (a.eval v):=by
    funext i;fin_cases i <;>rfl
  rw [renamed,Rel.pulled,params,rule_value]

def line:Rel 4:=
  let a:Term 4:=.var 3
  .or (eqv a N.up) (either (.read N.up) (limit N.up (renamed D.up Q.up a))
    (initial (.var 0) (.var 1) (.var 2) Q.up a))
def program:Family 3:=cycle (one N) line

theorem row (C n m a:ℕ) (ram:ℤ→Bool) (fit:a≤size (radix C n m)):
    let q:=radix C n m;let L:=size q
    rows 0 ram (program.rows (input C n m)) a=true ↔ a=L ∨
      if ram L=true then transition q (C*n) (readAt L ram) a
      else image q (weights C n) (pushRoot n m) a:=by
  let v:=input C n m
  have cap:(one N).eval v=size (radix C n m)+1:=by
    change N.eval v+1=_;rw [N_eq]
  let i:Fin ((one N).eval v):=⟨a,by rw [cap];omega⟩
  have work:=update (one N) line v ram i
  apply work.trans
  have room:N.up.eval (extend v i.val)≤(one N).eval v:=by rw [Term.lifted,cap,N_eq];omega
  simp only [line,Rel.holds,eqv_value,either_holds,initialMeaning]
  rw [limited (renamed D.up Q.up (.var 3)) N.up (extend v i.val) ram _ room,renamedMeaning]
  simp only [Term.lifted,cap,v,N_eq,D_eq,Q_eq,Nat.lt_succ_self,true_and]
  rfl

theorem root_ok (C n m:ℕ):Fits (radix C n m) (weights C n) (pushRoot n m):=by
  apply root_fit
  · rw [length_weights];unfold radix;omega
  · intro w hw;have h:=bound C n w hw;unfold radix;omega
  · unfold radix;omega
  · unfold radix;omega

end Paper7.NativeDfsBudget.Seed
#print axioms Paper7.NativeDfsBudget.Seed.row

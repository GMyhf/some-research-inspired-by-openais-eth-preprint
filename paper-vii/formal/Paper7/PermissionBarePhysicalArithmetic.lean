import Paper7.PermissionBarePhysicalField

/-! Exact source arithmetic for compact physical coordinates, including
integer division and remainder. A division instruction searches bounded
quotient and remainder and checks the full multiplication and addition. -/
namespace Paper7.PermissionBarePhysicalField
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation

def less (x y:Term k):Test k:=.eq ((x.plus (.constant 1)).minus y) (.constant 0)
theorem less_ (x y:Term k) (v:Fin k→ℕ):(less x y).holds v↔x.eval v<y.eval v:=by
  change x.eval v+1-y.eval v=0↔_;omega

def divMod (rem_:Bool) (x d out:Term k):Test k:=
  .some_ (x.plus (.constant 1)) (.some_ d.up (.both
    (.eq ((index.up.times d.up.up).plus index) x.up.up)
    (.eq out.up.up (if rem_ then index else index.up))))

theorem divMod_ok (r:Bool) (x d out:Term k) (v:Fin k→ℕ) (pos:0<d.eval v):
    (divMod r x d out).holds v ↔ out.eval v=(if r then x.eval v%d.eval v else x.eval v/d.eval v):=by
  simp only [divMod,Test.holds,Term.lifted,Term.plus,Term.eval,Bin.eval,index_value,Term.times_value]
  let X:=x.eval v;let H:=d.eval v;let Y:=out.eval v
  constructor
  · rintro ⟨q,_,z,hz,eq,h⟩
    have eq':X=H*q+z:=eq.symm.trans (congrArg (·+z) (Nat.mul_comm q H))
    have div:X/H=q:=by rw [eq',Nat.mul_add_div pos,Nat.div_eq_of_lt hz,Nat.add_zero]
    have mod_:X%H=z:=by rw [eq',Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hz]
    cases r
    · simp only [Bool.false_eq_true,if_false,Term.lifted,index_value] at h;exact h.trans div.symm
    · simp only [if_true,index_value] at h;exact h.trans mod_.symm
  · intro yes;refine ⟨X/H,Nat.lt_succ_of_le (Nat.div_le_self ..),X%H,Nat.mod_lt _ pos,?_,?_⟩
    · exact (congrArg (·+X%H) (Nat.mul_comm (X/H) H)).trans (Nat.div_add_mod X H)
    · cases r <;> simpa only [Bool.false_eq_true,if_false,if_true,Term.lifted,index_value] using yes

inductive Arithmetic where | add | sub | mul | div | mod
def Arithmetic.result (o:Arithmetic) (x y:ℕ):ℕ:=match o with
  | .add=>x+y | .sub=>x-y | .mul=>x*y | .div=>x/y | .mod=>x%y
def Arithmetic.instr (o:Arithmetic):Instruction 2:=fun u d=>.pure_ (match o with
  | .add=>.eq d ((u 0).plus (u 1)) | .sub=>.eq d ((u 0).minus (u 1)) | .mul=>.eq d ((u 0).times (u 1))
  | .div=>divMod false (u 0) (u 1) d | .mod=>divMod true (u 0) (u 1) d)

def Arithmetic.accepts (o:Arithmetic) (y:ℕ):Prop:=match o with | .div|.mod=>0<y | _=>True
def arithmetic (o:Arithmetic) (x y:Field k):Field k:=execute ![x,y]
  ((x.limit.plus (.constant 1)).times (y.limit.plus (.constant 1))) o.instr

theorem lift2 {p:Fin 2→Prop} (a:p 0) (b:p 1) (i:Fin 2):p i:=by fin_cases i <;>assumption
theorem calculated (o:Arithmetic) {u v:Field k} {e:Fin k→ℕ} {m:ℤ→Bool} {a x y:ℕ}
    (hx:Exact u e m a x) (hy:Exact v e m a y) (pos:o.accepts y):
    Exact (arithmetic o u v) e m a (o.result x y):=by
  let xs:Fin 2→ℕ:=![x,y]
  refine executed ![u,v] _ o.instr e m a xs _ (lift2 hx hy) ?_ ?_
  · rw [Term.times_value]
    let h:=u.limit.eval e;let d:=v.limit.eval e
    have B:x<h:=hx.1;have C:y<d:=hy.1
    have sum_:x+y<(h+1)*(d+1):=by nlinarith
    have mul_:x*y<(h+1)*(d+1):=Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
    have lo:x<(h+1)*(d+1):=by omega
    change _<(h+1)*(d+1);cases o with
    | add=>exact sum_
    | sub=>exact (Nat.sub_le ..).trans_lt lo
    | mul=>exact mul_
    | div=>exact (Nat.div_le_self ..).trans_lt lo
    | mod=>exact (Nat.mod_le ..).trans_lt lo
  · intro s u' d w h
    have l:(u' 0).eval w=x:=h 0;have r:(u' 1).eval w=y:=h 1
    cases o with
    | add=>change _=_+_↔_;rw [l,r];rfl
    | sub=>change _=_ - _↔_;rw [l,r];rfl
    | mul=>change d.eval w=((u' 0).times (u' 1)).eval w↔_;rw [Term.times_value,l,r];rfl
    | div=>exact (divMod_ok false _ _ _ w (r ▸ pos)).trans (by rw [l,r];rfl)
    | mod=>exact (divMod_ok true _ _ _ w (r ▸ pos)).trans (by rw [l,r];rfl)

abbrev Field.add (x y:Field k):=arithmetic .add x y
abbrev Field.sub (x y:Field k):=arithmetic .sub x y
abbrev Field.mul (x y:Field k):=arithmetic .mul x y
abbrev Field.quot (x y:Field k):=arithmetic .div x y
abbrev Field.rem (x y:Field k):=arithmetic .mod x y

theorem Exact.plus {u v:Field k} (hx:Exact u e m a x) (hy:Exact v e m a y):Exact (u.add v) e m a (x+y):=calculated .add hx hy trivial
theorem Exact.minus {u v:Field k} (hx:Exact u e m a x) (hy:Exact v e m a y):Exact (u.sub v) e m a (x-y):=calculated .sub hx hy trivial
theorem Exact.times {u v:Field k} (hx:Exact u e m a x) (hy:Exact v e m a y):Exact (u.mul v) e m a (x*y):=calculated .mul hx hy trivial
theorem Exact.div {u v:Field k} (hx:Exact u e m a x) (hy:Exact v e m a y) (pos:0<y):Exact (u.quot v) e m a (x/y):=calculated .div hx hy pos
theorem Exact.mod {u v:Field k} (hx:Exact u e m a x) (hy:Exact v e m a y) (pos:0<y):Exact (u.rem v) e m a (x%y):=calculated .mod hx hy pos

end Paper7.PermissionBarePhysicalField
#print axioms Paper7.PermissionBarePhysicalField.calculated

import Paper7.NativeDfsPointLevel
import Paper7.AlgebraPrecisionBudget

/-! All six per-point registers are functions of one genuine mesh
slot, the node width, and the schedule. None is part of the packet
advice. The precision and multiplicity are the original Hermite ones. -/
namespace Paper7.NativeDfsSchedule.Point
open FinitePrecision NativePole NativeHistogram NativeGraphTable NativePhysicalSlots.File NativeMesh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBarePhysicalField PermissionBareRecordRelation
abbrev Cell:=PermissionBarePhysicalField.Field

def powerOp:Instruction 3:=fun t z=>.and (.pure_ (less z ((t 1).plus (.constant 1)))) (powerAt (t 0) (t 1) (t 2) z)
def power (b u:Term k) (x:Cell k):Cell k:=execute ![input b,input u,x] (u.plus (.constant 1)) powerOp

theorem power_of (b u:Term k) (x:Cell k) (v:Fin k→ℕ) (ram:ℤ→Bool) (cap n:ℕ)
    (grid:Powers ram (b.eval v) (u.eval v) cap) (arg:Exact x v ram cap n) (small:2^n≤u.eval v):
    Exact (power b u x) v ram cap (2^n):=by
  let sizes:Fin 3→ℕ:=![b.eval v,u.eval v,n]
  apply executed _ _ powerOp v ram cap sizes _ (fun i=>by fin_cases i <;>first | exact arg | exact entered ..) (Nat.lt_succ_of_le small)
  intro d t z w args
  have B:(t 0).eval w=b.eval v:=args 0;have U:(t 1).eval w=u.eval v:=args 1;have N:(t 2).eval w=n:=args 2
  change (_ ∧ (powerAt (t 0) (t 1) (t 2) z).holds w ram cap)↔_
  change ((less z ((t 1).plus (.constant 1))).holds w ∧ _)↔_
  rw [less_]
  by_cases h:z.eval w≤u.eval v
  · rw [and_iff_right (by change z.eval w<(t 1).eval w+1;rw [U];omega)]
    have out:=read_power (t 0) (t 1) (t 2) z w ram cap
    rw [B,U,N] at out;exact out grid ((Nat.lt_two_pow_self (n:=n)).le.trans small) h
  · exact iff_of_false (fun yes=>h (by have p:=yes.1;change z.eval w<(t 1).eval w+1 at p;rw [U] at p;omega)) (fun eq=>h (eq ▸ small))

def levelOp:Instruction 4:=fun f z=>levelTest (f 0) (f 1) (f 2) (f 3) z
def levelOf (b u:Term k) (x y:Cell k):Cell k:=execute ![input b,input u,x,y] (u.plus (.constant 1)) levelOp

theorem true_level (b u:Term k) (x y:Cell k) (v:Fin k→ℕ) (ram:ℤ→Bool) (cap:ℕ)
    (o t:Word l) (neq:t≠o) (grid:Powers ram (b.eval v) (u.eval v) cap)
    (xx:Exact x v ram cap t.val) (yy:Exact y v ram cap o.val) (small:2^(level o t)≤u.eval v):
    Exact (levelOf b u x y) v ram cap (level o t):=by
  let sizes:Fin 4→ℕ:=![b.eval v,u.eval v,t.val,o.val]
  apply executed _ _ levelOp v ram cap sizes _ (fun i=>by fin_cases i <;>first | exact xx | exact yy | exact entered ..)
    (Nat.lt_succ_of_le ((Nat.lt_two_pow_self (n:=level o t)).le.trans small))
  intro d f z w args
  have B:(f 0).eval w=b.eval v:=args 0;have U:(f 1).eval w=u.eval v:=args 1
  apply tested _ _ _ _ z w ram cap o t neq (args 2) (args 3)
  · rwa [B,U]
  · rwa [U]

end Paper7.NativeDfsSchedule.Point
#print axioms Paper7.NativeDfsSchedule.Point.true_level

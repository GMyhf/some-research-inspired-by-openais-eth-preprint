import Paper7.NativeBarrierCarryValue
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Four actual carry registers. The matrix updates are precisely
A'_c += A_c w and B'_c += (B_c+2^k d A_c)w for each bit pair. -/
namespace Paper7.NativeBarrierCarry
open Finset Matrix
open scoped BigOperators Matrix
variable {R:Type} [CommRing R]
abbrev Register:=Bool×Bool
abbrev State (R:Type):=Register→R
def point (c:Bool) (lower:R):State R:=fun z=>if z.1=c then (if z.2 then lower else 1) else 0
def matrix (power:R) (w:Bool×Bool→R):Matrix Register Register R:=fun out old=>
  ∑xy:Bool×Bool,if next old.1 xy.1 xy.2=out.1 then
    (if out.2 then (if old.2 then w xy else power*(digit old.1 xy.1 xy.2:ℕ)*w xy)
      else (if old.2 then 0 else w xy)) else 0

theorem step_point (power lower:R) (w:Bool×Bool→R) (c:Bool):
    matrix power w *ᵥ point c lower=
      ∑xy:Bool×Bool,w xy•point (next c xy.1 xy.2) (lower+power*(digit c xy.1 xy.2:ℕ)):=by
  funext out
  rcases out with ⟨out,component⟩
  cases c <;> cases out <;> cases component <;>
    simp [Matrix.mulVec,dotProduct,matrix,point,Fintype.sum_prod_type,Fintype.univ_bool,next,digit,smul_eq_mul]
  all_goals ring

def initial:State R:=point false 0
def run:(n:ℕ)→(Fin n→Bool×Bool→R)→State R
  | 0,_=>initial
  | n+1,w=>matrix (2^n:R) (w (Fin.last n)) *ᵥ run n (fun i=>w i.castSucc)

theorem a_step (power:R) (w:Bool×Bool→R) (s:State R) (out:Bool):
    (matrix power w *ᵥ s) (out,false)=
      ∑c:Bool,∑xy:Bool×Bool,if next c xy.1 xy.2=out then s (c,false)*w xy else 0:=by
  cases out <;> simp [Matrix.mulVec,dotProduct,matrix,Fintype.sum_prod_type,Fintype.univ_bool,next]
  all_goals ring

theorem b_step (power:R) (w:Bool×Bool→R) (s:State R) (out:Bool):
    (matrix power w *ᵥ s) (out,true)=
      ∑c:Bool,∑xy:Bool×Bool,if next c xy.1 xy.2=out then
        (s (c,true)+power*(digit c xy.1 xy.2:ℕ)*s (c,false))*w xy else 0:=by
  cases out <;> simp [Matrix.mulVec,dotProduct,matrix,Fintype.sum_prod_type,Fintype.univ_bool,next,digit]
  all_goals ring

end Paper7.NativeBarrierCarry
#print axioms Paper7.NativeBarrierCarry.step_point
#print axioms Paper7.NativeBarrierCarry.a_step
#print axioms Paper7.NativeBarrierCarry.b_step

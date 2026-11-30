import Paper7.QuantumWireSegments
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A frontier is a separable state after fixing the true port bits of
earlier two-wire gates. A new gate updates exactly its own wires. -/
noncomputable section
namespace Paper7.QuantumFrontier
open QuantumCyclotomic QuantumGates QuantumSegments
open scoped BigOperators
abbrev Basis (n:ℕ):=Fin n→Bool
abbrev State (n:ℕ):=Basis n→ℂ
structure Front (n:ℕ) where
  bit:Basis n
  mat:Fin n→Matrix2 Word
def initial (x:Basis n):Front n:=⟨x,fun _=>ident⟩
def term (F:Front n) (y:Basis n) (i:Fin n):ℂ:=value (F.mat i (y i) (F.bit i))
def state (F:Front n) (y:Basis n):ℂ:=∏i,term F y i
def rest (F:Front n) (y:Basis n) (i:Fin n):ℂ:=∏j∈Finset.univ.erase i,term F y j
theorem split1 (F:Front n) (y:Basis n) (i:Fin n):state F y=term F y i*rest F y i:=(Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
theorem off (F G:Front n) (y z:Basis n) (i:Fin n) (equal:∀j,j≠i→term F y j=term G z j):rest F y i=rest G z i:=by
  apply Finset.prod_congr rfl;intro j hj;exact equal j (Finset.mem_erase.mp hj).1
def push (F:Front n) (i:Fin n) (g:Single):Front n:=⟨F.bit,Function.update F.mat i (comp (single g) (F.mat i))⟩
def oneStep (i:Fin n) (A:Matrix2 ℂ) (v:State n) (y:Basis n):ℂ:=
  A (y i) false*v (Function.update y i false)+A (y i) true*v (Function.update y i true)
theorem one_step (F:Front n) (i:Fin n) (g:Single):state (push F i g)=oneStep i (fun b a=>value (single g b a)) (state F):=by
  funext y
  have same (b:Bool):rest F (Function.update y i b) i=rest F y i:=
    off _ _ _ _ _ (fun j h=>by simp [term,Function.update_of_ne h])
  have unchanged:rest (push F i g) y i=rest F y i:=
    off _ _ _ _ _ (fun j h=>by simp [term,push,Function.update_of_ne h])
  rw [split1,unchanged,oneStep,split1 F _ i,split1 F _ i,same,same]
  simp only [term,push,Function.update_self,value_comp,complexComp];ring
theorem start (x y:Basis n):state (initial x) y=if y=x then 1 else 0:=by
  classical
  have node (i:Fin n):term (initial x) y i=if y i=x i then 1 else 0:=by
    by_cases h:y i=x i <;>simp [term,initial,ident,identity,h]
  unfold state;simp only [node];by_cases h:y=x
  · subst y;simp
  · rw [if_neg h];obtain ⟨i,ne⟩:=Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg ne)
#print axioms one_step
#print axioms start
end Paper7.QuantumFrontier
end

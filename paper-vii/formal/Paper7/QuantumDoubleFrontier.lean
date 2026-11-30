import Paper7.QuantumWireFrontier
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The four physical port bits are independently summed. The two
outgoing deltas remove the two output indices exactly, leaving the
ordinary two-wire matrix action on the original basis state. -/
noncomputable section
namespace Paper7.QuantumFrontier
open QuantumCyclotomic QuantumGates QuantumSegments
open scoped BigOperators
abbrev Pair:=Bool×Bool
def set2 {A:Type} (x:Fin n→A) (i j:Fin n) (a b:A):Fin n→A:=Function.update (Function.update x i a) j b
def patch (y:Basis n) (i j:Fin n) (a:Pair):Basis n:=set2 y i j a.1 a.2
def side (y:Basis n) (i j:Fin n):Pair:=(y i,y j)
def idle (F:Front n) (i j:Fin n) (o:Pair):Front n:=⟨patch F.bit i j o,set2 F.mat i j ident ident⟩
def bilocal (F:Front n) (i j:Fin n) (a:Pair):ℂ:=value (F.mat i a.1 (F.bit i))*value (F.mat j a.2 (F.bit j))
def outside (F:Front n) (y:Basis n) (i j:Fin n):ℂ:=∏k∈(Finset.univ.erase i).erase j,term F y k
theorem outside_eq (F G:Front n) (y z:Basis n) (i j:Fin n)
    (ok:∀k,k≠i→k≠j→term F y k=term G z k):outside F y i j=outside G z i j:=by
  apply Finset.prod_congr rfl;intro k hk;obtain ⟨kj,hk⟩:=Finset.mem_erase.mp hk;exact ok k (Finset.mem_erase.mp hk).1 kj
theorem separated (F:Front n) (y:Basis n) (i j:Fin n) (ne:i≠j):
    state F y=bilocal F i j (side y i j)*outside F y i j:=by
  have m:j∈Finset.univ.erase i:=Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩
  rw [split1 F y i,rest,←Finset.mul_prod_erase (Finset.univ.erase i) (term F y) m];unfold bilocal side outside term;ring
theorem patched (F:Front n) (y:Basis n) (i j:Fin n) (ne:i≠j) (a:Pair):
    state F (patch y i j a)=bilocal F i j a*outside F y i j:=by
  rw [separated _ _ _ _ ne]
  have out:=outside_eq F F (patch y i j a) y i j (fun k ki kj=>by simp [term,patch,set2,Function.update_of_ne ki,Function.update_of_ne kj])
  rw [out];simp [side,patch,set2,Function.update_of_ne ne]
theorem idle_ (F:Front n) (y:Basis n) (i j:Fin n) (ne:i≠j) (o:Pair):
    state (idle F i j o) y=if side y i j=o then outside F y i j else 0:=by
  rw [separated _ _ _ _ ne]
  have out:=outside_eq (idle F i j o) F y y i j (fun k ki kj=>by simp [term,idle,patch,set2,Function.update_of_ne ki,Function.update_of_ne kj])
  rw [out]
  by_cases a:y i=o.1 <;>by_cases b:y j=o.2 <;>simp [bilocal,idle,side,patch,set2,Function.update_of_ne ne,ident,identity,Prod.ext_iff,a,b]
def twoStep (i j:Fin n) (B:Pair→Pair→ℂ) (v:State n) (y:Basis n):ℂ:=∑a:Pair,B (side y i j) a*v (patch y i j a)
def branch (F:Front n) (i j:Fin n) (g:Double) (a o:Pair):ℂ:=bilocal F i j a*value (pair g o a)
theorem two_step (F:Front n) (i j:Fin n) (ne:i≠j) (g:Double) (y:Basis n):
    (∑a:Pair,∑o:Pair,branch F i j g a o*state (idle F i j o) y)=twoStep i j (fun o a=>value (pair g o a)) (state F) y:=by
  unfold twoStep;apply Finset.sum_congr rfl;intro a _
  rw [patched _ _ _ _ ne];simp_rw [idle_ F y i j ne]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,branch];ring
#print axioms two_step
end Paper7.QuantumFrontier
end

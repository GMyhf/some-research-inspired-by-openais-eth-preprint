import Paper7.QuantumCircuitMass
import Paper7.QuantumPrefixReader
import Mathlib.Data.Fin.Tuple.Basic

/-! The actual circuit defines the implicit marginal tree. Its root is
the public integer 2^k, not a separately supplied normalizing weight. -/
noncomputable section
namespace Paper7.QuantumOutputs
open QuantumFrontier (Basis)
open QuantumCircuit QuantumMarginal QuantumSampler QuantumSurd
open scoped Classical BigOperators
def bits:(n:ℕ)→Bits n≃Basis n
  | 0=>⟨fun _ i=>Fin.elim0 i,fun _=>(),fun x=>by cases x;rfl,fun _=>by funext i;exact Fin.elim0 i⟩
  | n+1=>(Equiv.prodCongr (Equiv.refl Bool) (bits n)).trans (Fin.consEquiv (fun _:Fin (n+1)=>Bool))
def tree:(n:ℕ)→(Bits n→Pair)→Tree n
  | 0,f=>.leaf (f ())
  | n+1,f=>.split (tree n (fun y=>f (false,y))) (tree n (fun y=>f (true,y)))
def agrees:(n:ℕ)→List Bool→Bits n→Bool
  | _,[],_=>true
  | 0,_::_,_=>false
  | n+1,b::s,(v,vs)=>(b==v)&&agrees n s vs
theorem leaves (n:ℕ) (f:Bits n→Pair) (y:Bits n):weight (tree n f) y=f y:=by
  induction n with | zero=>cases y;rfl | succ n ih=>rcases y with ⟨b,y⟩;cases b <;>exact ih _ _
theorem nonnegative (n:ℕ) (f:Bits n→Pair) (h:∀y,0≤QuantumSurd.value (f y)):Nonnegative (tree n f):=by
  induction n with | zero=>exact h () | succ n ih=>exact ⟨ih _ (fun z=>h (false,z)),ih _ (fun z=>h (true,z))⟩
theorem rootSum (n:ℕ) (f:Bits n→Pair):QuantumSurd.value (total (tree n f))=∑y,QuantumSurd.value (f y):=by
  induction n with
  | zero=>change _=∑y:Unit,QuantumSurd.value (f y);simp [tree,total]
  | succ n ih=>
    change QuantumSurd.value (add _ _)=(∑y:Bool×Bits n,QuantumSurd.value (f y))
    rw [add_value,ih,ih,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
theorem queried (n:ℕ) (f:Bits n→Pair) (s:List Bool):
    QuantumSurd.value (lookup (tree n f) s)=∑y,if agrees n s y then QuantumSurd.value (f y) else 0:=by
  induction n generalizing s with
  | zero=>cases s with
    | nil=>simp only [lookup,agrees,if_true,rootSum]
    | cons=>simp [lookup,tree,agrees,QuantumSurd.value]
  | succ n ih=>
    cases s with
    | nil=>simp only [lookup,agrees,if_true,rootSum]
    | cons b s=>
      change _=∑y:Bool×Bits n,if agrees (n+1) (b::s) y then QuantumSurd.value (f y) else 0
      rw [Fintype.sum_prod_type,Fintype.sum_bool];cases b <;>simp [tree,lookup,ih,agrees]
theorem point (gs:List (Gate n)) (x y:Basis n):marginal gs x y Finset.univ=prob gs x y:=by
  have ok (z:Basis n):allowed Finset.univ y z ↔ z=y:=by simp [allowed,funext_iff]
  simp [marginal,ok]
def coefficient (gs:List (Gate n)) (x:Basis n) (s:Bits n):Pair:=two gs x (bits n s) Finset.univ
theorem coeff (gs:List (Gate n)) (x:Basis n) (y:Bits n):
    QuantumSurd.value (coefficient gs x y)=2^(denom gs)*prob gs x (bits n y):=by
  have h:=(QuantumMarginal.original gs x (bits n y) Finset.univ).2.2;rw [point] at h
  have denom_ne:(2:ℝ)^denom gs≠0:=by positivity
  rw [eq_div_iff denom_ne] at h;exact h.symm.trans (mul_comm ..)
def source (gs:List (Gate n)) (x:Basis n):Tree n:=tree n (coefficient gs x)
theorem orig_height (gs:List (Gate n)) (x:Basis n):QuantumSurd.value (total (source gs x))=2^(denom gs):=by
  rw [source,rootSum];simp_rw [coeff];rw [←Finset.mul_sum,Equiv.sum_comp (bits n) (prob gs x),QuantumMass.normalized,mul_one]
theorem pair_injective:Function.Injective QuantumSurd.value:=by
  intro a b h
  have s:QuantumSurd.value (sub a b)=0:=by rw [value_sub,h,sub_self]
  have z:=vanishing (sub a b) |>.mp s
  have A:=congrArg Pair.a z;have B:=congrArg Pair.b z
  cases a;cases b;simp [sub] at A B;congr 1 <;>omega
def initial (gs:List (Gate n)):Pair:=⟨2^(denom gs),0⟩
theorem initial_root (gs:List (Gate n)) (x:Basis n):initial gs=total (source gs x):=by
  apply pair_injective;rw [orig_height];simp [initial,QuantumSurd.value]
theorem positive_ (gs:List (Gate n)) (x:Basis n):Nonnegative (source gs x):=by
  apply nonnegative;intro y;rw [coeff];exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)
#print axioms initial_root
#print axioms queried
end Paper7.QuantumOutputs
end

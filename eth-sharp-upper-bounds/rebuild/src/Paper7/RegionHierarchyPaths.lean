import Paper7.ReductionMachineCalls
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Paper7.RegionHierarchy

/-- Successors appear by their earlier indices in the supplied topological order. -/
structure Diagram (n:ℕ) where
  children:Fin n→List (Fin n)
  earlier:∀v u,u∈children v → u.val<v.val

inductive Prefix (D:Diagram n):Fin n→Fin n→List (Fin n)→Prop where
  | stop (v:Fin n):Prefix D v v [v]
  | descend {v u last:Fin n} {rest:List (Fin n)}:u∈D.children v → Prefix D u last rest → Prefix D v last (v::rest)

theorem Prefix.depth {D:Diagram n} {v e:Fin n} {xs:List (Fin n)} (p:Prefix D v e xs):xs.length≤v.val+1:=by
  induction p with
  | stop=>simp
  | descend edge _ ih=>have less:=D.earlier _ _ edge;simp only [List.length_cons];omega

def largest (weight:α→ℕ):List α→ℕ
  | []=>0
  | x::xs=>max (weight x) (largest weight xs)

theorem largest_dominates (f:α→ℕ) {xs:List α} {x:α} (h:x∈xs):f x≤largest f xs:=by
  induction xs with
  | nil=>simp at h
  | cons y ys ih=>
    rcases List.mem_cons.mp h with eq|mem
    · subst y;exact le_max_left ..
    · exact (ih mem).trans (le_max_right ..)

theorem largest_attained (f:α→ℕ) (xs:List α) (h:0<largest f xs):∃x∈xs,f x=largest f xs:=by
  induction xs with
  | nil=>exact (Nat.not_lt_zero _ h).elim
  | cons x xs ih=>
    by_cases atHead:largest f xs≤f x
    · exact ⟨x,List.mem_cons_self ..,(max_eq_left atHead).symm⟩
    · have tail_:f x≤largest f xs:=by omega
      obtain ⟨y,inside,eq⟩:=ih (by omega)
      exact ⟨y,List.mem_cons_of_mem _ inside,eq.trans (max_eq_right tail_).symm⟩

def exponent (toll height:Fin n→ℕ) (last:Fin n) (prefix_:List (Fin n)):ℕ:=height last+(prefix_.map toll).sum

theorem local_leaf (h s:ℕ):2^s*(4*2^h)=2^(h+(s+2)):=by
  rw [show h+(s+2)=s+(2+h) by omega,pow_add,pow_add];rfl

/-- Unroll the one-region charge along an actual path prefix. Local private work
enters only at its last vertex. An internal vertex may be the maximizer. -/
theorem actual_prefix (D:Diagram n) (time_ height slope:Fin n→ℕ)
    (local_:∀v,time_ v≤2^slope v*(1+2^height v+largest time_ (D.children v))) (v:Fin n):
    ∃e xs,Prefix D v e xs ∧ time_ v≤2^exponent (fun i=>slope i+2) height e xs:=by
  generalize eq:v.val=j
  induction j using Nat.strong_induction_on generalizing v with
  | h j ih=>
    let toll:=fun i=>slope i+2
    let lim:=largest time_ (D.children v)
    have two:0<2^height v:=Nat.two_pow_pos _
    by_cases leaf:lim≤2^height v
    · refine ⟨v,[v],Prefix.stop v,?_⟩
      have less:1+2^height v+lim≤4*2^height v:=by omega
      have raw:time_ v≤2^(height v+(slope v+2)):=(local_ v).trans ((Nat.mul_le_mul_left _ less).trans_eq (local_leaf ..))
      simpa only [exponent,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using raw
    · obtain ⟨u,edge,hit⟩:=largest_attained time_ (D.children v) (by change 0<lim;omega)
      have price:time_ u=lim:=hit
      obtain ⟨e,xs,path,bound⟩:=ih u.val (eq ▸ D.earlier _ _ edge) u rfl
      let E:=exponent toll height e xs
      have less:1+2^height v+lim≤4*time_ u:=by omega
      have step_:time_ v≤2^slope v*(4*2^E):=(local_ v).trans (Nat.mul_le_mul_left _ (less.trans (Nat.mul_le_mul_left _ bound)))
      refine ⟨e,v::xs,Prefix.descend edge path,?_⟩
      apply step_.trans_eq;rw [local_leaf];congr 1
      change (height e+(xs.map toll).sum)+(slope v+2)=height e+((slope v+2)+(xs.map toll).sum)
      omega

end Paper7.RegionHierarchy
#print axioms Paper7.RegionHierarchy.actual_prefix
#print axioms Paper7.RegionHierarchy.Prefix.depth


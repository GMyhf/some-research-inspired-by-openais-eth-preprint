import Paper7.RegionHierarchyPaths
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

namespace Paper7.RegionHierarchy
open ReductionCalls

abbrev Interface (a:Fin n→ℕ) (v:Fin n):=Fin (a v)→Bool

/-- Every adaptive request includes all bits required by the receiving region. -/
structure Request (D:Diagram n) (a:Fin n→ℕ) (v:Fin n) where
  dst:Fin n
  edge:dst∈D.children v
  bits:Interface a dst

structure Code (D:Diagram n) (a:Fin n→ℕ) (S:Type) where
  body:(v:Fin n)→Interface a v→Plan S (Request D a v) (List Bool) (List Bool)

def Code.evaluate {D:Diagram n} {a:Fin n→ℕ} (P:Code D a S) (v:Fin n) (x:Interface a v):List Bool:=
  result (fun q=>P.evaluate q.dst q.bits) (P.body v x)
termination_by v.val
decreasing_by exact D.earlier _ _ q.edge

def Code.answer {D:Diagram n} {a:Fin n→ℕ} (P:Code D a S) {v:Fin n} (q:Request D a v):=P.evaluate q.dst q.bits

theorem Code.formula {D:Diagram n} {a:Fin n→ℕ} (P:Code D a S) (v:Fin n) (x:Interface a v):
    P.evaluate v x=result P.answer (P.body v x):=by
  conv_lhs=>rw [Code.evaluate]
  rfl

/-- Each invocation pays its own local steps, two control transitions per
successor visit, and the runtime of every visit including repeated addresses. -/
def Code.fee {D:Diagram n} {a:Fin n→ℕ} (P:Code D a S) (v:Fin n) (x:Interface a v):ℕ:=
  let r:=P.body v x;let qs:=queries P.answer r
  localWork P.answer r+2*qs.length+(qs.map (fun q=>P.fee q.dst q.bits)).sum
termination_by v.val
decreasing_by exact D.earlier _ _ q.edge

def Code.own {D:Diagram n} {a:Fin n→ℕ} (P:Code D a S) (v:Fin n) (x:Interface a v):=
  localWork P.answer (P.body v x)+2*(queries P.answer (P.body v x)).length

def Code.space {D:Diagram n} {a:Fin n→ℕ} (P:Code D a S) (frame:(v:Fin n)→Interface a v→ℕ) (v:Fin n) (x:Interface a v):ℕ:=
  frame v x+largest (fun q=>P.space frame q.dst q.bits) (queries P.answer (P.body v x))
termination_by v.val
decreasing_by exact D.earlier _ _ q.edge

theorem Code.correct {D:Diagram n} {a:Fin n→ℕ} (P:Code D a S) (specified:(v:Fin n)→Interface a v→List Bool)
    (law:∀v x,result (fun q:Request D a v=>specified q.dst q.bits) (P.body v x)=specified v x) (v:Fin n) (x:Interface a v):
    P.evaluate v x=specified v x:=by
  generalize eq:v.val=j
  induction j using Nat.strong_induction_on generalizing v with
  | h j ih=>
    have call_:P.answer (v:=v)=fun q=>specified q.dst q.bits:=by
      funext q;exact ih q.dst.val (eq ▸ D.earlier _ _ q.edge) q.dst q.bits rfl
    rw [P.formula,call_,law]

theorem largest_le (f:α→ℕ) (xs:List α) (N:ℕ) (h:∀x∈xs,f x≤N):largest f xs≤N:=by
  by_cases pos:0<largest f xs
  · obtain ⟨x,hx,eq⟩:=largest_attained f xs pos;exact eq ▸ h x hx
  · omega

noncomputable def words (a:Fin n→ℕ) (v:Fin n):List (Interface a v):=Finset.univ.toList
theorem word_mem (a:Fin n→ℕ) (v:Fin n) (x:Interface a v):x∈words a v:=by simp [words]

noncomputable def Code.worst {D:Diagram n} {a:Fin n→ℕ} (P:Code D a S) (v:Fin n):ℕ:=largest (P.fee v) (words a v)

theorem Code.path_time {D:Diagram n} {a:Fin n→ℕ} (P:Code D a S) (height slope:Fin n→ℕ)
    (base:∀v x,P.own v x≤2^slope v*(1+2^height v)) (visits:∀v x,(queries P.answer (P.body v x)).length≤2^slope v)
    (v:Fin n) (x:Interface a v):
    ∃last xs,Prefix D v last xs ∧ P.fee v x≤2^exponent (fun i=>slope i+2) height last xs:=by
  have per (i:Fin n):P.worst i≤2^slope i*(1+2^height i+largest P.worst (D.children i)):=by
    apply largest_le;intro y _
    let B:=largest P.worst (D.children i);let qs:=queries P.answer (P.body i y)
    have child (q:Request D a i):P.fee q.dst q.bits≤B:=
      (largest_dominates _ (word_mem a q.dst q.bits)).trans (largest_dominates P.worst q.edge)
    have sum_: (qs.map (fun q=>P.fee q.dst q.bits)).sum≤qs.length*B:=bounded_sum qs _ B (fun q _=>child q)
    have count:=Nat.mul_le_mul_right B (visits i y)
    conv_lhs=>rw [Code.fee]
    change P.own i y+(qs.map (fun q=>P.fee q.dst q.bits)).sum≤2^slope i*(1+2^height i+B)
    rw [Nat.mul_add];exact Nat.add_le_add (base i y) (sum_.trans count)
  obtain ⟨e,xs,path,cap⟩:=actual_prefix D P.worst height slope per v
  exact ⟨e,xs,path,(largest_dominates _ (word_mem a v x)).trans cap⟩

theorem Code.stack_bound {D:Diagram n} {a:Fin n→ℕ} (P:Code D a S) (frame:(v:Fin n)→Interface a v→ℕ) (U:ℕ)
    (small:∀v x,frame v x≤U) (v:Fin n) (x:Interface a v):P.space frame v x≤(v.val+1)*U:=by
  generalize eq:v.val=j
  induction j using Nat.strong_induction_on generalizing v with
  | h j ih=>
    have child (q:Request D a v):P.space frame q.dst q.bits≤j*U:=by
      have lt:q.dst.val<j:=eq ▸ D.earlier _ _ q.edge
      exact (ih q.dst.val lt q.dst q.bits rfl).trans (Nat.mul_le_mul_right U lt)
    conv_lhs=>rw [Code.space]
    rw [Nat.add_mul,Nat.one_mul,show j*U+U=U+j*U from Nat.add_comm ..]
    exact Nat.add_le_add (small v x) (largest_le _ _ _ (fun q _=>child q))

end Paper7.RegionHierarchy
#print axioms Paper7.RegionHierarchy.Code.correct
#print axioms Paper7.RegionHierarchy.Code.path_time
#print axioms Paper7.RegionHierarchy.Code.stack_bound


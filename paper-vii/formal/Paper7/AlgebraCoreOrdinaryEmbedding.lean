import Paper7.AlgebraBridgeOrdinaryFirstTrue
import Paper7.AlgebraBridgeOrdinaryGraphOps
import Mathlib.Order.Interval.Finset.Fin

/-! Greedy finite-placedSet embedding of a total-degree-three core into
a protected arena. The selected location is the actual first eligible
vertex. No embedding or successful choice sequence is an input. -/
noncomputable section
namespace Paper7.PermissionCoreOrdinary
open Finset Equiv PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files
open scoped Classical

structure Problem where
  host:GraphFile
  core:GraphFile
  arena:Finset (Fin host.n)
  first:Fin host.n
  last:Fin host.n
  degree:ℕ
  first_inside:first∈arena
  host_symm:∀x y,host.edge x y=host.edge y x
  core_symm:∀x y,core.edge x y=core.edge y x
  core_no_loop:∀x,core.edge x x=false
  core_degree:∀x,(univ.filter (fun y=>core.edge x y=true)).card≤3
  host_degree:∀x∈arena,(univ.filter (fun y=>host.edge x y=true)).card≤degree
  room:core.n+2+4*degree≤arena.card

namespace Problem
def raw (p:Problem):Word:=pair p.host.raw
  (pair p.core.raw (pair (table (fun v=>decide (v∈p.arena)))
    (pair (tally p.first.val) (pair (tally p.last.val) (tally p.degree)))))
def bad (p:Problem) (x:Fin p.host.n):Finset (Fin p.host.n):=
  univ.filter (fun y=>p.host.edge x y=true)
def near (p:Problem) (x:Fin p.core.n):Finset (Fin p.core.n):=
  univ.filter (fun y=>p.core.edge x y=true)
theorem positive (p:Problem):0<p.host.n:=Nat.zero_lt_of_lt p.first.isLt
theorem core_le (p:Problem):p.core.n≤p.host.n:=by
  have r:=p.room
  have h:=card_le_univ p.arena
  rw [Fintype.card_fin] at h
  omega
theorem bad_bound (p:Problem) (x:Fin p.host.n) (hx:x∈p.arena):(p.bad x).card≤p.degree:=p.host_degree x hx
theorem near_bound (p:Problem) (x:Fin p.core.n):(p.near x).card≤3:=p.core_degree x
end Problem

structure State (p:Problem) where
  done:ℕ
  bounded:done≤p.core.n
  assign:Fin p.core.n→Fin p.host.n
  inj:∀x y:Fin p.core.n,x.val<done→y.val<done→assign x=assign y→x=y
  placed:∀x:Fin p.core.n,x.val<done→assign x∈p.arena ∧ assign x≠p.first ∧
    assign x≠p.last ∧ p.host.edge p.first (assign x)=false
  allowed:∀x y:Fin p.core.n,x.val<done→y.val<done→p.core.edge x y=true→
    p.host.edge (assign x) (assign y)=false

namespace State
def placedSet {p:Problem} (s:State p):Finset (Fin p.core.n):=univ.filter (fun x=>x.val<s.done)
theorem prefix_size {p:Problem} (s:State p):s.placedSet.card=s.done:=by
  by_cases h:s.done<p.core.n
  · have eq:s.placedSet=Iio (⟨s.done,h⟩:Fin p.core.n):=by
      ext x
      simp only [placedSet,mem_filter,mem_univ,true_and,mem_Iio,Fin.lt_iff_val_lt_val]
    rw [eq,Fin.card_Iio]
  · have same:s.done=p.core.n:=by have b:=s.bounded;omega
    have eq:s.placedSet=univ:=by
      ext x
      simp only [placedSet,mem_filter,mem_univ,true_and,same,x.isLt]
    rw [eq,card_univ,Fintype.card_fin,same]

def matrix {p:Problem} (s:State p):GraphFile:=⟨p.host.n,fun x y=>
  if h:x.val<p.core.n then decide (s.assign ⟨x.val,h⟩=y) else false⟩
def raw {p:Problem} (s:State p):Word:=pair p.raw (pair (tally s.done) s.matrix.raw)

def initial (p:Problem):State p:=
  ⟨0,Nat.zero_le _,fun _=>p.first,by intro x y h;omega,by intro x h;omega,by intro x y h;omega⟩
end State

structure Step where
  problem:Problem
  state:State problem
  room:state.done<problem.core.n

namespace Step
def vertex (j:Step):Fin j.problem.core.n:=⟨j.state.done,j.room⟩
def Eligible (j:Step) (v:Fin j.problem.host.n):Prop:=
  v∈j.problem.arena ∧ v≠j.problem.first ∧ v≠j.problem.last ∧
    j.problem.host.edge j.problem.first v=false ∧
    ∀x:Fin j.problem.core.n,x.val<j.state.done→j.state.assign x≠v ∧
      (j.problem.core.edge j.vertex x=true→j.problem.host.edge (j.state.assign x) v=false)

theorem available (j:Step):∃v,j.Eligible v:=by
  let near:=j.state.placedSet∩j.problem.near j.vertex
  let holes:=near.biUnion (fun x=>j.problem.bad (j.state.assign x))
  let used:=({j.problem.first,j.problem.last}:Finset (Fin j.problem.host.n)) ∪
    (j.state.placedSet.image j.state.assign ∪ (j.problem.bad j.problem.first ∪ holes))
  have small:holes.card≤3*j.problem.degree:=calc
    _ ≤ ∑x∈near,(j.problem.bad (j.state.assign x)).card:=card_biUnion_le
    _ ≤ ∑_x∈near,j.problem.degree:=sum_le_sum (fun x hx=>j.problem.bad_bound _
      (j.state.placed x ((mem_filter.mp (mem_inter.mp hx).1).2)).1)
    _ = near.card*j.problem.degree:=by simp
    _ ≤ 3*j.problem.degree:=Nat.mul_le_mul_right _
      ((card_le_card (inter_subset_right (s₁:=j.state.placedSet) (s₂:=j.problem.near j.vertex))).trans
        (j.problem.near_bound j.vertex))
  have used_bound:used.card≤2+j.state.done+4*j.problem.degree:=by
    have a:({j.problem.first,j.problem.last}:Finset (Fin j.problem.host.n)).card≤2:=
      (card_insert_le ..).trans (by simp)
    have b:(j.state.placedSet.image j.state.assign).card≤j.state.done:=card_image_le.trans j.state.prefix_size.le
    have c:=j.problem.bad_bound j.problem.first j.problem.first_inside
    have h:=card_union_le ({j.problem.first,j.problem.last}:Finset (Fin j.problem.host.n))
      (j.state.placedSet.image j.state.assign∪(j.problem.bad j.problem.first∪holes))
    have h':=card_union_le (j.state.placedSet.image j.state.assign) (j.problem.bad j.problem.first∪holes)
    have h'':=card_union_le (j.problem.bad j.problem.first) holes
    dsimp only [used]
    omega
  have less:used.card<j.problem.arena.card:=by have a:=j.problem.room;have b:=j.room;omega
  obtain ⟨v,inside,outside⟩:=exists_mem_notMem_of_card_lt_card less
  have free:v∉({j.problem.first,j.problem.last}:Finset (Fin j.problem.host.n)) ∧
      v∉j.state.placedSet.image j.state.assign ∧ v∉j.problem.bad j.problem.first ∧ v∉holes:=by
    simpa only [used,mem_union,not_or] using outside
  have ends:v≠j.problem.first ∧ v≠j.problem.last:=by simpa using free.1
  refine ⟨v,inside,ends.1,ends.2,?_,?_⟩
  · simpa only [Problem.bad,mem_filter,mem_univ,true_and,Bool.not_eq_true] using free.2.2.1
  · intro x hx
    have placedSet:x∈j.state.placedSet:=mem_filter.mpr ⟨mem_univ _,hx⟩
    refine ⟨fun eq=>free.2.1 (mem_image.mpr ⟨x,placedSet,eq⟩),?_⟩
    intro edge
    have clear:v∉j.problem.bad (j.state.assign x):=fun h=>free.2.2.2
      (mem_biUnion.mpr ⟨x,mem_inter.mpr ⟨placedSet,mem_filter.mpr ⟨mem_univ _,edge⟩⟩,h⟩)
    simpa only [Problem.bad,mem_filter,mem_univ,true_and,Bool.not_eq_true] using clear

def search (j:Step):FirstTrue:=⟨⟨j.problem.host.n,j.problem.positive,fun v=>decide (j.Eligible v)⟩,by
  obtain ⟨v,hv⟩:=j.available
  exact ⟨v,decide_eq_true hv⟩⟩
def chosen (j:Step):Fin j.problem.host.n:=j.search.chosen
theorem chosen_eligible (j:Step):j.Eligible j.chosen:=of_decide_eq_true j.search.chosen_true
def updated (j:Step) (x:Fin j.problem.core.n):Fin j.problem.host.n:=
  if x=j.vertex then j.chosen else j.state.assign x

theorem update_placed (j:Step) (x:Fin j.problem.core.n) (hx:x.val<j.state.done+1):
    j.updated x∈j.problem.arena ∧ j.updated x≠j.problem.first ∧
      j.updated x≠j.problem.last ∧ j.problem.host.edge j.problem.first (j.updated x)=false:=by
  by_cases same:x=j.vertex
  · simpa only [updated,if_pos same] using
      ⟨j.chosen_eligible.1,j.chosen_eligible.2.1,j.chosen_eligible.2.2.1,j.chosen_eligible.2.2.2.1⟩
  · have old:x.val<j.state.done:=by have ne:x.val≠j.state.done:=fun h=>same (Fin.ext h);omega
    simpa only [updated,if_neg same] using j.state.placed x old

theorem update_injective (j:Step) (x y:Fin j.problem.core.n)
    (hx:x.val<j.state.done+1) (hy:y.val<j.state.done+1) (eq:j.updated x=j.updated y):x=y:=by
  by_cases a:x=j.vertex <;>by_cases b:y=j.vertex
  · exact a.trans b.symm
  · have old:y.val<j.state.done:=by have ne:y.val≠j.state.done:=fun h=>b (Fin.ext h);omega
    have no:=(j.chosen_eligible.2.2.2.2 y old).1
    exact (no (by simpa only [updated,if_pos a,if_neg b] using eq.symm)).elim
  · have old:x.val<j.state.done:=by have ne:x.val≠j.state.done:=fun h=>a (Fin.ext h);omega
    have no:=(j.chosen_eligible.2.2.2.2 x old).1
    exact (no (by simpa only [updated,if_neg a,if_pos b] using eq)).elim
  · have ox:x.val<j.state.done:=by have ne:x.val≠j.state.done:=fun h=>a (Fin.ext h);omega
    have oy:y.val<j.state.done:=by have ne:y.val≠j.state.done:=fun h=>b (Fin.ext h);omega
    exact j.state.inj x y ox oy (by simpa only [updated,if_neg a,if_neg b] using eq)

theorem update_allowed (j:Step) (x y:Fin j.problem.core.n)
    (hx:x.val<j.state.done+1) (hy:y.val<j.state.done+1) (edge:j.problem.core.edge x y=true):
    j.problem.host.edge (j.updated x) (j.updated y)=false:=by
  by_cases a:x=j.vertex <;>by_cases b:y=j.vertex
  · have no:=j.problem.core_no_loop j.vertex
    rw [a,b,no] at edge
    contradiction
  · have old:y.val<j.state.done:=by have ne:y.val≠j.state.done:=fun h=>b (Fin.ext h);omega
    have good:=(j.chosen_eligible.2.2.2.2 y old).2 (a ▸ edge)
    rw [j.problem.host_symm] at good
    simpa only [updated,if_pos a,if_neg b] using good
  · have old:x.val<j.state.done:=by have ne:x.val≠j.state.done:=fun h=>a (Fin.ext h);omega
    have rev:j.problem.core.edge j.vertex x=true:=by rw [j.problem.core_symm,b] at edge;exact edge
    have good:=(j.chosen_eligible.2.2.2.2 x old).2 rev
    simpa only [updated,if_neg a,if_pos b] using good
  · have ox:x.val<j.state.done:=by have ne:x.val≠j.state.done:=fun h=>a (Fin.ext h);omega
    have oy:y.val<j.state.done:=by have ne:y.val≠j.state.done:=fun h=>b (Fin.ext h);omega
    simpa only [updated,if_neg a,if_neg b] using j.state.allowed x y ox oy edge

def result (j:Step):State j.problem:=
  ⟨j.state.done+1,j.room,j.updated,j.update_injective,j.update_placed,j.update_allowed⟩

end Step
end Paper7.PermissionCoreOrdinary
#print axioms Paper7.PermissionCoreOrdinary.Step.available
#print axioms Paper7.PermissionCoreOrdinary.Step.update_allowed

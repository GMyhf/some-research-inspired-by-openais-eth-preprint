import Paper7.AlgebraBridgeOrdinaryFirstTrue
import Paper7.AlgebraPermissionDenseCycle

/-! Actual finite state for constructing a dense allowed cycle.
The state stores its membership bank and successor matrix. Inserting
one new vertex changes precisely two successor rows, with every
other row preserved. This is the constructive step used below. -/
noncomputable section
namespace Paper7.PermissionDenseOrdinary
open Finset Equiv PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files

structure Instance where
  graph:GraphFile
  degree:ℕ
  symmetric:∀x y,graph.edge x y=graph.edge y x
  bounded:∀x,(univ.filter (fun y=>graph.edge x y=true)).card≤degree
  room:4*degree+1<graph.n

namespace Instance
def bad (p:Instance) (x:Fin p.graph.n):Finset (Fin p.graph.n):=
  univ.filter (fun y=>p.graph.edge x y=true)
def raw (p:Instance):Word:=pair (tally p.degree) p.graph.raw
theorem positive (p:Instance):0<p.graph.n:=by have:=p.room;omega
theorem bad_bound (p:Instance) (x:Fin p.graph.n):(p.bad x).card≤p.degree:=p.bounded x
theorem bad_symmetric (p:Instance) (x y:Fin p.graph.n):y∈p.bad x↔x∈p.bad y:=by
  simp only [bad,mem_filter,mem_univ,true_and,p.symmetric x y]
end Instance

structure State (p:Instance) where
  order:List (Fin p.graph.n)
  nodup:order.Nodup
  tip:Fin p.graph.n
  inside:tip∈order

namespace State
def members {p:Instance} (s:State p) (x:Fin p.graph.n):Bool:=decide (x∈s.order)
def successor {p:Instance} (s:State p):GraphFile:=
  ⟨p.graph.n,fun x y=>decide (s.order.formPerm x=y)⟩
def count {p:Instance} (s:State p):ℕ:=s.order.toFinset.card
def raw {p:Instance} (s:State p):Word:=pair p.raw
  (pair (tally s.tip.val) (pair (table s.members) s.successor.raw))
def PathGood {p:Instance} (s:State p):Prop:=∀x∈s.order,x≠s.tip→s.order.formPerm x∉p.bad x
def CycleGood {p:Instance} (s:State p):Prop:=∀x∈s.order,s.order.formPerm x∉p.bad x

theorem count_positive {p:Instance} (s:State p):0<s.count:=
  Finset.card_pos.mpr ⟨s.tip,List.mem_toFinset.mpr s.inside⟩
theorem count_le {p:Instance} (s:State p):s.count≤p.graph.n:=
  (Finset.card_le_univ s.order.toFinset).trans_eq (Fintype.card_fin _)

def point (p:Instance):State p:=
  ⟨[⟨0,p.positive⟩],by simp,⟨0,p.positive⟩,by simp⟩
theorem point_good (p:Instance):(point p).PathGood:=by
  intro x hx ne
  have eq:x=(point p).tip:=List.mem_singleton.mp hx
  exact (ne eq).elim
theorem point_count (p:Instance):(point p).count=1:=by simp [count,point]

end State

structure Insert (p:Instance) where
  state:State p
  vertex:Fin p.graph.n
  fresh:vertex∉state.order

namespace Insert
theorem exists_order {p:Instance} (j:Insert p):∃M:List (Fin p.graph.n),
    M.Nodup ∧ M.toFinset=insert j.vertex j.state.order.toFinset ∧
      M.formPerm j.state.tip=j.vertex ∧ M.formPerm j.vertex=j.state.order.formPerm j.state.tip ∧
      ∀z∈j.state.order,z≠j.state.tip→M.formPerm z=j.state.order.formPerm z:=
  PermissionCycleInsertion.after j.state.order j.state.nodup j.state.tip j.vertex j.state.inside j.fresh

def order {p:Instance} (j:Insert p):List (Fin p.graph.n):=Classical.choose j.exists_order
theorem properties {p:Instance} (j:Insert p):
    j.order.Nodup ∧ j.order.toFinset=insert j.vertex j.state.order.toFinset ∧
      j.order.formPerm j.state.tip=j.vertex ∧ j.order.formPerm j.vertex=j.state.order.formPerm j.state.tip ∧
      ∀z∈j.state.order,z≠j.state.tip→j.order.formPerm z=j.state.order.formPerm z:=
  Classical.choose_spec j.exists_order

def grown {p:Instance} (j:Insert p):State p:=⟨j.order,j.properties.1,j.vertex,by
  apply List.mem_toFinset.mp
  rw [j.properties.2.1]
  exact mem_insert_self _ _⟩

theorem grown_members {p:Instance} (j:Insert p) (x:Fin p.graph.n):
    x∈j.grown.order↔x=j.vertex ∨ x∈j.state.order:=by
  change x∈j.order↔x=j.vertex ∨ x∈j.state.order
  rw [←List.mem_toFinset,j.properties.2.1,mem_insert,List.mem_toFinset]

theorem grown_count {p:Instance} (j:Insert p):j.grown.count=j.state.count+1:=by
  change j.order.toFinset.card=j.state.order.toFinset.card+1
  rw [j.properties.2.1,card_insert_of_notMem (by simpa only [List.mem_toFinset] using j.fresh)]

theorem grown_next {p:Instance} (j:Insert p) (x:Fin p.graph.n):
    j.grown.order.formPerm x=
      if x=j.state.tip then j.vertex else if x=j.vertex then j.state.order.formPerm j.state.tip else j.state.order.formPerm x:=by
  by_cases h:x=j.state.tip
  · rw [if_pos h,h]
    exact j.properties.2.2.1
  · rw [if_neg h]
    by_cases v:x=j.vertex
    · rw [if_pos v,v]
      exact j.properties.2.2.2.1
    · rw [if_neg v]
      by_cases inside:x∈j.state.order
      · exact j.properties.2.2.2.2 x inside h
      · have outside:x∉j.grown.order:=fun hx=>(j.grown_members x).mp hx |>.elim v inside
        rw [List.formPerm_apply_of_notMem outside,List.formPerm_apply_of_notMem inside]

theorem path_good {p:Instance} (j:Insert p) (old:j.state.PathGood)
    (edge:j.vertex∉p.bad j.state.tip):j.grown.PathGood:=by
  intro x hx ne
  have different:x≠j.vertex:=ne
  have original:x∈j.state.order:=((j.grown_members x).mp hx).resolve_left different
  rw [j.grown_next]
  by_cases tip:x=j.state.tip
  · simpa only [if_pos tip,tip] using edge
  · rw [if_neg tip,if_neg different]
    exact old x original tip

theorem cycle_good {p:Instance} (j:Insert p) (old:j.state.PathGood)
    (front:j.vertex∉p.bad j.state.tip) (back:j.state.order.formPerm j.state.tip∉p.bad j.vertex):j.grown.CycleGood:=by
  intro x hx
  rcases (j.grown_members x).mp hx with rfl|original
  · exact j.properties.2.2.2.1 ▸ back
  · by_cases tip:x=j.state.tip
    · subst x
      exact j.properties.2.2.1 ▸ front
    · exact j.properties.2.2.2.2 x original tip ▸ old x original tip

end Insert
end Paper7.PermissionDenseOrdinary
#print axioms Paper7.PermissionDenseOrdinary.Insert.grown_next
#print axioms Paper7.PermissionDenseOrdinary.Insert.cycle_good

import Paper7.AlgebraDenseOrdinaryEnlarge
import Paper7.NativeValueTotalFile

/-! A uniform visit either retains the current cycle or inserts the
requested missing vertex. The decision reads its membership cell. -/
noncomputable section
namespace Paper7.PermissionDenseOrdinary
open Finset Equiv PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

structure Visit where
  problem:Instance
  state:State problem
  good:state.CycleGood
  big:2*problem.degree<state.count
  vertex:Fin problem.graph.n

namespace Visit
def raw (j:Visit):Word:=pair j.state.raw (tally j.vertex.val)
def enlarge (j:Visit) (h:j.vertex∉j.state.order):Enlarge:=
  ⟨j.problem,j.state,j.good,j.big,j.vertex,h⟩
def result (j:Visit):State j.problem:=
  if h:j.vertex∈j.state.order then j.state else (j.enlarge h).result

theorem result_good (j:Visit):j.result.CycleGood:=by
  unfold result
  split_ifs with h
  · exact j.good
  · exact (j.enlarge h).result_good
theorem result_ge (j:Visit):j.state.count≤j.result.count:=by
  unfold result
  split_ifs with h
  · exact le_refl _
  · rw [(j.enlarge h).result_count]
    exact Nat.le_succ _
theorem result_big (j:Visit):2*j.problem.degree<j.result.count:=j.big.trans_le j.result_ge
theorem result_members (j:Visit) (x:Fin j.problem.graph.n):
    x∈j.result.order↔x=j.vertex ∨ x∈j.state.order:=by
  unfold result
  split_ifs with h
  · exact ⟨Or.inr,fun p=>p.elim (fun e=>e ▸ h) id⟩
  · exact (j.enlarge h).result_members x

theorem member_file:Computes raw (fun j=>[j.state.members j.vertex]):=by
  have src:Computes raw raw:=(copy raw).computes
  exact table_read (fun j:Visit=>j.problem.graph.n) (fun j=>j.state.members)
    Visit.vertex src.second (State.members_file src.first)

def left (j:Enlarge):Visit:=⟨j.problem,j.state,j.good,j.big,j.vertex⟩
def right (j:{j:Visit // j.vertex∈j.state.order}):Visit:=j.val

theorem original:Computes raw (fun j=>j.result.raw):=by
  apply Computes.partition raw (fun j=>j.result.raw) (fun j=>j.state.members j.vertex)
    (NativeValueOracle.Capped.totalize member_file) left right
  · exact Enlarge.original.congr (fun j=>by
      change j.result.raw=(if h:j.vertex∈j.state.order then j.state else ((left j).enlarge h).result).raw
      rw [dif_neg j.fresh]
      rfl)
  · apply (copy (raw ∘ right)).computes.first.congr
    intro j
    change j.val.state.raw=j.val.result.raw
    rw [result,dif_pos j.property]
  · intro j
    by_cases h:j.vertex∈j.state.order
    · exact Or.inr ⟨⟨j,h⟩,rfl,by simp only [State.members,h,decide_true]⟩
    · exact Or.inl ⟨j.enlarge h,rfl,by simp only [State.members,h,decide_false]⟩

end Visit
end Paper7.PermissionDenseOrdinary
#print axioms Paper7.PermissionDenseOrdinary.Visit.result_members
#print axioms Paper7.PermissionDenseOrdinary.Visit.original

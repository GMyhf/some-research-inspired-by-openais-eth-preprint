import Paper7.NormalBarrierOwnedGraphSource
import Paper7.NativeDfsFrameEnvelope
import Paper7.NormalBarrierFieldParameters
/-! An edgeless original graph uses unit positive bounds for the D1
schedule. All sites and private variables remain, and the selected field
formula agrees with the literal zero-scale formula as well. -/
noncomputable section
namespace Paper7.NormalBarrier.ExtensionNetwork
open NativeDfsActive

def Source.unitHost (a:Source):Source where
  graph:={a.graph with s:=max 1 a.graph.s,delta:=1}
  width:=a.width
  hidden:=a.hidden
  owner:=a.owner
  accept:=a.accept
  test:=a.test

theorem Source.edgeless (a:Source) (he:a.graph.E=0):History.RootBounds a.unitHost.base 1:=by
  have empty {E V:ℕ} (h:E=0) (x:Fin E→Fin V) (v:Fin V):Fintype.card {i:Fin E//x i=v}=0:=by
    subst E;exact Fintype.card_eq_zero
  refine ⟨(by decide : 0<1),Nat.le_max_left ..,(by decide : 0<1),(by decide : 0<1),?_,?_,?_⟩
  · change a.graph.E≤_;rw [he];exact Nat.zero_le _
  · intro v;change Fintype.card {i:Fin a.graph.E//a.graph.x i=v}≤_;rw [empty he];exact Nat.zero_le _
  · intro v;change Fintype.card {i:Fin a.graph.E//a.graph.y i=v}≤_;rw [empty he];exact Nat.zero_le _

theorem unit_degree (s w:ℕ):FieldParameters.degree (max 1 s) w=FieldParameters.degree s w:=by
  cases s with
  | zero=>simp [FieldParameters.degree]
  | succ s=>rw [Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le _))]

theorem Source.empty_same (a:Source):a.unitHost.model=a.model ∧
    FieldParameters.degree a.unitHost.graph.s a.width=FieldParameters.degree a.graph.s a.width:=⟨rfl,unit_degree ..⟩
end Paper7.NormalBarrier.ExtensionNetwork
#print axioms Paper7.NormalBarrier.ExtensionNetwork.Source.edgeless

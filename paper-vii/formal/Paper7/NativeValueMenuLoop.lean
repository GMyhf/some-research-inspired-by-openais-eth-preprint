import Paper7.NativeDfsPolynomialBatch
import Paper7.NativeDfsPolynomialChoice

/-! An empty jet has zero coordinates. The actual batch controller
branches on the measured count and also handles such empty lists. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 1200000

theorem collected {α:Type} (src:α→Files.Word) (N:α→ℕ) (chunk:α→ℕ→Files.Word)
    (count_:Prints src (fun a=>tally (N a)))
    (call_:Computes (fun q:Σa,Fin (N a)=>pair (src q.1) (tally q.2.val)) (fun q=>chunk q.1 q.2.val)):
    Computes src (fun a=>NativeDfsBatch.collected (chunk a) (N a)):=by
  let out:=fun a=>NativeDfsBatch.collected (chunk a) (N a)
  let mark:=fun a=>decide (0<N a)
  have flag:Prints src (fun a=>[mark a]):=by
    apply (count_.ifEmpty (constant src [false]) (constant src [true])).congr
    intro a
    simp only [tally,List.length_replicate,mark]
    by_cases z:N a=0
    · simp [z]
    · simp [z,Nat.pos_of_ne_zero z]
  let L:Type:={a:α//N a=0}
  let R:Type:={a:α//0<N a}
  let l:L→α:=Subtype.val
  let r:R→α:=Subtype.val
  have empty:Computes (src∘l) (out∘l):=by
    apply (constant (src∘l) []).computes.congr
    intro a
    change []=NativeDfsBatch.collected (chunk a.val) (N a.val)
    rw [a.property];rfl
  have nonempty:Computes (src∘r) (out∘r):=by
    have h:=((copy src).both count_).computes.reindex r
    apply h.then_ (Computes.batch (src∘r) (N∘r) (fun a=>chunk a.val) (fun a=>a.property) _)
    exact call_.reindex (fun j:Σa:R,Fin (N (r a))=>⟨j.1.val,j.2⟩)
  apply Computes.partition src out mark flag l r empty nonempty
  intro a
  by_cases z:N a=0
  · exact .inl ⟨⟨a,z⟩,rfl,by simp [mark,z]⟩
  · exact .inr ⟨⟨a,Nat.pos_of_ne_zero z⟩,rfl,decide_eq_true (Nat.pos_of_ne_zero z)⟩

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.collected

import Paper7.AlgebraPermissionHighPieces

/-! The four possible physical edge types of a closed two-piece chain.
Only its left-to-left quadrant can depend on the left relation. -/
namespace Paper7.PermissionHighJoinLaw
open PermissionHighPieces
open scoped Classical
noncomputable section
variable {X:Type}[Fintype X][DecidableEq X](s t:X)(B:Piece)(G:X→X→Prop)
def segment :Piece:=⟨X,inferInstance,inferInstance,G,s,t⟩
def law:X⊕B.V→X⊕B.V→Prop
  | .inl a,.inl b=>G a b
  | .inl a,.inr b=>a=t ∧ b=B.start
  | .inr a,.inl b=>a=B.stop ∧ b=s
  | .inr a,.inr b=>a≠B.stop ∧ B.allow a b

theorem truth (A:Piece)(x y:A.V):closed A x y=true ↔
    (x=A.stop ∧ y=A.start) ∨ (x≠A.stop ∧ A.allow x y):=by
  by_cases h:x=A.stop <;> simp [closed,h]

theorem entry (u v:X⊕B.V):closed (join (segment s t G) B) u v=true ↔ law s t B G u v:=by
  refine (truth (join (segment s t G) B) u v).trans ?_
  cases u <;> cases v <;> simp [law,join,segment,PermissionBridgeOrder.chain]

#print axioms entry
end
end Paper7.PermissionHighJoinLaw

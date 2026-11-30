import Paper7.QuantumActiveWires
import Paper7.QuantumNativeNetwork

/-! The chronological numbering of all original tensor slots is explicit.
A two-wire record emits its two finished wire segments and its own
four-port gate. The remaining slots are the named terminal wires. -/
noncomputable section
namespace Paper7.QuantumNetwork
open QuantumGates QuantumCyclotomic QuantumSegments QuantumFrontier QuantumCircuit
theorem stages_append (u v:List (Gate n)):stages (u++v)=stages u+stages v:=by
  induction u with
  | nil=>simp [stages]
  | cons g u ih=>cases g <;>simp [stages,ih];omega
theorem prepare_append (u v:List (Gate n)) (r:ℕ) (F:Form n):
    let a:=prepare u r F;let b:=prepare v (r+stages u) a.2
    prepare (u++v) r F=(a.1++b.1,b.2):=by
  induction u generalizing r F with
  | nil=>simp [stages,prepare]
  | cons g u ih=>
    cases g with
    | single i g=>exact ih _ _
    | double i j distinct g=>
      simp only [List.cons_append,prepare,stages,List.cons_append]
      rw [ih];simp only [Nat.add_assoc,Nat.add_comm]
theorem prepare_length (gs:List (Gate n)) (r:ℕ) (F:Form n):(prepare gs r F).1.length=3*stages gs:=by
  induction gs generalizing r F with
  | nil=>rfl
  | cons g gs ih=>cases g <;>simp [prepare,stages,ih];omega
theorem middle_slots (u v:List (Gate n)) (x z:Basis n) (i j:Fin n) (dist:i≠j) (g:Double):
    let r:=stages u;let F:=(prepared u x).2;let a:=(prepared u x).1
    ∃tail,compile (u++Gate.double i j dist g::v) 0 (start x) z=
      a++[.segment (F.start i) (.port (leftIn r)) (F.mat i),
        .segment (F.start j) (.port (rightIn r)) (F.mat j),.gate r g]++tail ∧ a.length=3*r:=by
  let F:=(prepared u x).2;let r:=stages u
  refine ⟨(prepare v (r+1) (reset F r i j)).1++finished (prepare v (r+1) (reset F r i j)).2 z,?_,prepare_length ..⟩
  rw [emitted,prepare_append,Nat.zero_add]
  simp [prepared,prepare,F,r,List.append_assoc]
theorem terminal_slots (gs:List (Gate n)) (x z:Basis n):
    let F:=(prepared gs x).2;let a:=(prepared gs x).1
    compile gs 0 (start x) z=a++List.ofFn (fun i=>Tensor.segment (F.start i) (.boundary (z i)) (F.mat i)) ∧
      a.length=3*stages gs:=⟨emitted ..,prepare_length ..⟩
#print axioms middle_slots
end Paper7.QuantumNetwork
end

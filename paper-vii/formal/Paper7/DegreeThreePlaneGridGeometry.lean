import Paper7.DegreeThreePlaneGridTables

/-! An actual straight-line drawing of figure 8 with its eight exposed
ports. All real intersections of the 88 enabled edges are checked
against the complete numerical geometry, and then transferred to the
mathematical 56-new-vertex graph of the tour equivalence. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Patch

def safe (i j:ℕ):Prop:=
  let a:=src i;let b:=dst i;let c:=src j;let d:=dst j
  apart (point a) (point b) (point c) (point d) ∨
  ((a=c ∨ a=d) ∧ pin (point a) (point b) (point c) (point d) (point a)) ∨
  ((b=c ∨ b=d) ∧ pin (point a) (point b) (point c) (point d) (point b))
instance (i j:ℕ):Decidable (safe i j):=by unfold safe;infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem locations:∀i j:Fin 64,point i=point j→i=j:=by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem ends:∀i:Fin 104,active i=true→src i≠dst i:=by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem noSkipped:∀(i:Fin 104)(v:Fin 64),active i=true→
    boxed (point (src i)) (point (dst i)) (point v)→v.val=src i ∨ v.val=dst i:=by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private theorem pairs:∀i j:Fin 104,active i=true→active j=true→i≠j→safe i j:=by decide

noncomputable def embedded:Drawing (PlaneCross.graph boundary 0 1 2 3).G:=by
  apply checkedStraight original point
  · intro i hi j hj eq
    exact congrArg Fin.val (locations ⟨i,dimensions.1 ▸ hi⟩ ⟨j,dimensions.1 ▸ hj⟩ eq)
  · intro i hi live
    let a:Fin 104:=⟨i,dimensions.2 ▸ hi⟩
    obtain ⟨s,t,l⟩:=actual_table a
    change code.src a≠code.dst a
    rw [s,t];exact ends a (l ▸ live)
  · intro i hi live v hv inside_
    let a:Fin 104:=⟨i,dimensions.2 ▸ hi⟩
    obtain ⟨s,t,l⟩:=actual_table a
    change boxed (point (code.src a)) (point (code.dst a)) (point v) at inside_
    change v=code.src a ∨ v=code.dst a
    rw [s,t] at inside_ ⊢
    exact noSkipped a ⟨v,dimensions.1 ▸ hv⟩ (l ▸ live) inside_
  · intro i hi j hj li lj diff
    let a:Fin 104:=⟨i,dimensions.2 ▸ hi⟩
    let b:Fin 104:=⟨j,dimensions.2 ▸ hj⟩
    obtain ⟨s,t,l⟩:=actual_table a;obtain ⟨u,v,r⟩:=actual_table b
    have found:=pairs a b (l ▸ li) (r ▸ lj) (fun eq=>diff (congrArg Fin.val eq))
    change (let _:=code.src a;let _:=code.dst a;let _:=code.src b;let _:=code.dst b;_)
    dsimp only
    change (apart (point (code.src a)) (point (code.dst a)) (point (code.src b)) (point (code.dst b)) ∨ _)
    dsimp only [safe] at found
    rw [←s,←t,←u,←v] at found
    exact found

theorem planar:Planar (PlaneCross.graph boundary 0 1 2 3).G:=⟨embedded⟩

end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Patch
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Patch.planar

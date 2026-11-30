import Paper7.NativeDfsArchiveKeys
import Paper7.NativeDfsComparedFields

/-! A charged physical equality test for complete, possibly differently
sized tagged wire-key bit words. -/
namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7
open NativeDfsControl.Files NativeDfsControl.Parts
open NativeDfsNetwork.Directory.Creation.Assemble
open NativePhysicalSlots.Stream NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation CircuitLanguages CircuitLanguages.Preparation
open ReductionLanguages hiding pair

def wordsEqual (a b : Span k) : Rel k :=
  .and (.pure_ (.eq a.size b.size)) (NativeDfsControl.Archive.equal a.size a.start b.start)

theorem words_equal_iff {a b : Span k} {v : Fin k → Nat} {m : Int → Bool} {C : Nat}
    {x y : Word} (h₁ : Has a v m C x) (h₂ : Has b v m C y) :
    (wordsEqual a b).holds v m C ↔ x=y := by
  change (a.size.eval v=b.size.eval v ∧
    (NativeDfsControl.Archive.equal a.size a.start b.start).holds v m C) ↔ _
  rw [h₁.length_,h₂.length_]
  by_cases hh : x.length=y.length
  · let f : Fin x.length → Bool := x.get
    let g : Fin x.length → Bool := fun i=>y.get ⟨i.val,hh ▸ i.isLt⟩
    have hf : List.ofFn f=x := List.ofFn_get _
    have hg : List.ofFn g=y := by
      apply List.ext_getElem
      · simp [hh]
      · intro i hi hj
        simp [g,List.get_eq_getElem]
    have eq := NativeDfsControl.Archive.equal_ a.size a.start b.start v m C x.length f g
      h₁.length_ h₁.room (by rw [hh]; exact h₂.room)
      (by rw [hf]; exact h₁.view_)
      (by rw [hg,hh]; exact h₂.view_)
    rw [and_iff_right hh,eq]
    exact ⟨fun h=>by rw [←hf,←hg,h],fun h=>List.ofFn_injective (hf.trans (h.trans hg.symm))⟩
  · exact iff_of_false (fun h=>hh h.1) (fun h=>hh (congrArg List.length h))

theorem physical_word_equality {I : Type} (x y : I → Word) :
    Prints (fun i=>pair (x i) (y i)) (fun i=>if x i=y i then [true] else []) := by
  let q : Rel 2 := wordsEqual (first source) (second source)
  let p := switch q (literal [true]) (literal [])
  apply primitive _ _ (tagged source p)
  intro i
  let xs := pair (x i) (y i)
  let n := xs.length
  have h := pair_within (original xs) (n+1) (n+1)
    (Nat.lt_succ_self _) (Nat.lt_succ_self _) p
  apply h.1.trans
  dsimp only [p]
  rw [switch_,literal_,literal_]
  have eq : q.holds (extend (fun _ : Fin 1=>xs.length) (x i).length) (memory xs) (n+1) ↔ x i=y i := by
    apply words_equal_iff
    · exact ⟨h.2.1.length_,h.2.1.room.trans (Nat.le_succ _),h.2.1.view_⟩
    · exact ⟨h.2.2.length_,h.2.2.room.trans (Nat.le_succ _),h.2.2.view_⟩
  by_cases b : x i=y i
  · rw [if_pos (eq.mpr b),if_pos b]
  · rw [if_neg (fun h=>b (eq.mp h)),if_neg b]

#print axioms words_equal_iff
#print axioms physical_word_equality
end
end SharpETH.Fixed.Producer


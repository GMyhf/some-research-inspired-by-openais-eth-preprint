import Paper7.DegreeThreeXorSignals

/-! Either surviving tail of an old geometrical arc retains its truth
after opening an XOR ladder at an interior location. Successive taps
on a variable edge may therefore continue along the physical uncut
portion leading toward its other occurrences. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Tap
open XorGraph
open scoped Classical
variable {V E:Type} [DecidableEq V] [Fintype V] (G:Graph V E) (a b:E)
omit [DecidableEq V] [Fintype V] in
private theorem modeA (z:Choices G a b):z.1=true ↔ z.2.val.Uses a:=by
  rcases z with ⟨m,p,h⟩;cases m
  · exact iff_of_false (by decide:false≠true) h.2
  · exact iff_of_true rfl h.1
omit [DecidableEq V] [Fintype V] in
private theorem modeB (z:Choices G a b):z.1=false ↔ z.2.val.Uses b:=by
  rcases z with ⟨m,p,h⟩;cases m
  · exact iff_of_true rfl h.1
  · exact iff_of_false (by decide:true≠false) h.2

theorem enteredA (z:Choices G a b):
    (build G a b z).Uses (.inr 0) ↔ z.2.val.Uses a:=by
  change encode a b (z.2.val.edge (G.src a))=.inr 0↔z.2.val.edge (G.src a)=a
  unfold encode;split_ifs with ha hb
  · exact iff_of_true rfl ha
  · simp [ha]
  · simp [ha]
theorem enteredB (ne:a≠b) (z:Choices G a b):
    (build G a b z).Uses (.inr 2) ↔ z.2.val.Uses b:=by
  change encode a b (z.2.val.edge (G.src b))=.inr 2↔z.2.val.edge (G.src b)=b
  unfold encode;split_ifs with ha hb
  · simp [ha,ne]
  · exact iff_of_true rfl hb
  · simp [hb]
theorem exitedA (z:Choices G a b):
    (build G a b z).Uses (.inr 1) ↔ z.2.val.Uses a:=by
  apply Iff.trans _ (modeA G a b z)
  change Sum.inr (α:=Retained a b) (internal z.1 6)=Sum.inr (1:Fin 14)↔z.1=true
  rw [Sum.inr.injEq];cases z.1 <;>decide
theorem exitedB (z:Choices G a b):
    (build G a b z).Uses (.inr 3) ↔ z.2.val.Uses b:=by
  apply Iff.trans _ (modeB G a b z)
  change Sum.inr (α:=Retained a b) (internal z.1 1)=Sum.inr (3:Fin 14)↔z.1=false
  rw [Sum.inr.injEq];cases z.1 <;>decide

theorem original (ne:a≠b) (t:{u:G.Tour//Exclusive G a b u}):
    ((originalEquiv G a b ne t).Uses (.inr 0) ↔t.val.Uses a) ∧
    ((originalEquiv G a b ne t).Uses (.inr 1) ↔t.val.Uses a) ∧
    ((originalEquiv G a b ne t).Uses (.inr 2) ↔t.val.Uses b) ∧
    ((originalEquiv G a b ne t).Uses (.inr 3) ↔t.val.Uses b):=by
  let z:=(choiceEquiv G a b).symm t
  have src:z.2.val=t.val:=congrArg Subtype.val ((choiceEquiv G a b).apply_symm_apply t)
  change ((build G a b z).Uses _ ↔ _) ∧ ((build G a b z).Uses _ ↔ _) ∧
    ((build G a b z).Uses _ ↔ _) ∧ ((build G a b z).Uses _ ↔ _)
  rw [enteredA,exitedA,enteredB G a b ne,exitedB,src]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩
end Paper7.DegreeThreeHamiltonian.PlaneCross.Tap
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Tap.original

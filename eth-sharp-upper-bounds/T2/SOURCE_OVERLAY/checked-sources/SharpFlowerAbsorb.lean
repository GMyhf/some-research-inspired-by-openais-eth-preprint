import SharpFlowerRawListsSem

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl.Files
open Paper7.NativeDfsLeaf.MaskFile (choose)

structure Absorption where
  row : Row
  earlierRank : ℕ
  testedRank : ℕ

def Absorption.input (a : Absorption) : Word :=
  pair a.row.input (pair (tally a.earlierRank) (tally a.testedRank))

def Absorption.blocked (a : Absorption) : Prop :=
  a.row.H ⊆ a.row.C ∧ (¬ a.row.C ⊆ a.row.H ∨ a.earlierRank<a.testedRank)

instance (a : Absorption) : Decidable a.blocked := inferInstanceAs (Decidable (_ ∧ _))

/-- A source clause rules out the tested row precisely if it is a
proper subset, or an equal clause with smaller source position. -/
theorem obstruction (a : Absorption) :
    a.blocked ↔ a.row.H ⊂ a.row.C ∨ a.row.H=a.row.C ∧ a.earlierRank<a.testedRank := by
  simp only [Absorption.blocked, Finset.ssubset_iff_subset_ne]
  constructor
  · rintro ⟨sub,h|h⟩
    · exact Or.inl ⟨sub,fun e=>h (e ▸ Finset.Subset.refl _)⟩
    · by_cases eq : a.row.H=a.row.C
      · exact Or.inr ⟨eq,h⟩
      · exact Or.inl ⟨sub,eq⟩
  · rintro (⟨sub,neq⟩ | ⟨eq,earlier⟩)
    · exact ⟨sub,Or.inl (fun rev=>neq (Finset.Subset.antisymm sub rev))⟩
    · exact ⟨eq ▸ Finset.Subset.refl _,Or.inr earlier⟩

/-- Actual candidate suppression test. Reads two occupied masks and
two actual unary positions, with no supplied containment, equality
or earlier test bits. -/
theorem actual_absorption : Prints Absorption.input (fun a=>[decide a.blocked]) := by
  let s := Absorption.input
  have p : Prints s (fun a=>a.row.input) := fst_ _ _
  have q : Prints s (fun a=>pair (tally a.earlierRank) (tally a.testedRank)) := snd_ _ _
  let swap (a : Absorption) : Row := ⟨a.row.n,a.row.C,a.row.H⟩
  have rev : Prints s (fun a=>(swap a).input) := p.second.both p.first
  have ab := p.then_ (actual_subset.reindex Absorption.row)
  have ba := rev.then_ (actual_subset.reindex swap)
  have prior : Prints s (fun a=>[decide (a.earlierRank<a.testedRank)]) := by
    apply (q.then_ (lessThan _ _)).congr
    intro a
    simp [tally]
  apply (choose ab (choose ba prior (constant s [true])) (constant s [false])).congr
  intro a
  by_cases lr : a.row.H⊆a.row.C <;> by_cases rl : a.row.C⊆a.row.H <;>
    simp [Absorption.blocked,swap,lr,rl]

#print axioms actual_absorption
end ETHSharpOuter.SparseDfs.Flower


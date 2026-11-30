import Paper7.TruthInlining
import Mathlib.Data.List.Dedup
import Mathlib.Data.Finset.Card

/-! An actual two-state shared DAG checks exactly one selected member of
a declared list in at most 5m+2 instructions. Repeated names are removed
before gate emission, preserving the unique-edge semantics. -/

namespace Paper7.ExactOneCircuit

open SharedCircuit TruthComposition

variable {E : Type}

structure State (E : Type) where
  length : ℕ
  body : Program (TruthCNF.Gate E) length
  zero : Fin length
  one : Fin length

def build : List E → State E
  | [] => ⟨2,.push (.push .empty (.constant true)) (.constant false),(0 : Fin 1).succ,0⟩
  | e::es =>
    let p := build es
    ⟨p.length+5,
      .push (.push (.push (.push (.push p.body (.input e))
        (.binary (fun a b => a && !b) p.zero.succ 0))
        (.binary (fun a b => a && !b) p.one.succ.succ (0 : Fin (p.length+1)).succ))
        (.binary (· && ·) p.zero.succ.succ.succ (0 : Fin (p.length+1)).succ.succ))
        (.binary (· || ·) (0 : Fin (p.length+3)).succ 0),
      (0 : Fin (p.length+2)).succ.succ.succ,0⟩

theorem build_length (s : List E) : (build s).length=5*s.length+2 := by
  induction s with
  | nil => rfl
  | cons e es ih => simp only [build,ih,List.length_cons]; omega

theorem build_correct (s : List E) (z : E → Bool) :
    ((build s).body.run (TruthCNF.Gate.value z) (build s).zero=true ↔ (s.filter z).length=0) ∧
    ((build s).body.run (TruthCNF.Gate.value z) (build s).one=true ↔ (s.filter z).length=1) := by
  induction s with
  | nil =>
    change (true=true ↔ 0=0) ∧ (false=true ↔ 0=1)
    simp
  | cons e es ih =>
    rcases ih with ⟨hz,ho⟩
    change (((build es).body.run (TruthCNF.Gate.value z) (build es).zero && !z e)=true ↔
      ((e::es).filter z).length=0) ∧
      ((((build es).body.run (TruthCNF.Gate.value z) (build es).one && !z e) ||
        ((build es).body.run (TruthCNF.Gate.value z) (build es).zero && z e))=true ↔
      ((e::es).filter z).length=1)
    cases h : z e <;> simp [h,hz,ho]

variable [DecidableEq E]

theorem count_one_iff (s : List E) (hs : s.Nodup) (z : E → Bool) :
    (s.filter z).length=1 ↔ ∃! e, e∈s ∧ z e=true := by
  rw [← List.toFinset_card_of_nodup (hs.filter z),Finset.card_eq_one]
  constructor
  · rintro ⟨e,he⟩
    have hm : e∈(s.filter z).toFinset := by rw [he]; simp
    refine ⟨e,by simpa using hm,?_⟩
    intro a ha
    have hh : a∈(s.filter z).toFinset := by simpa using ha
    rw [he] at hh
    exact Finset.mem_singleton.mp hh
  · rintro ⟨e,he,hu⟩
    refine ⟨e,?_⟩
    ext a
    simp only [List.mem_toFinset,List.mem_filter,Finset.mem_singleton]
    exact ⟨hu a,fun h => h ▸ he⟩

def compile (s : List E) : Circuit E :=
  let p := build s.dedup
  ⟨p.length,p.body,p.one⟩

theorem compile_correct (s : List E) (z : E → Bool) :
    (compile s).eval z=true ↔ ∃! e, e∈s ∧ z e=true := by
  change (build s.dedup).body.run (TruthCNF.Gate.value z) (build s.dedup).one=true ↔ _
  rw [(build_correct s.dedup z).2,count_one_iff _ (List.nodup_dedup s)]
  simp only [List.mem_dedup]

theorem compile_length (s : List E) : (compile s).length≤5*s.length+2 := by
  have h := (List.dedup_sublist s).length_le
  change (build s.dedup).length≤_
  rw [build_length]
  omega

#print axioms build_correct
#print axioms count_one_iff
#print axioms compile_correct
#print axioms compile_length

end Paper7.ExactOneCircuit

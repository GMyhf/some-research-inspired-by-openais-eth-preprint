import Paper7.WilliamsIKWProtocolCircuit
import Paper7.WilliamsIKWProtocolObstruction
import Paper7.WilliamsTableauRawCompiler

/-! A protocol length may be fixed by the input length before Merlin
supplies the candidate circuit. Extra Boolean summation variables leave
the zero test for the original C1 invariant. -/
namespace Paper7.WilliamsIKW.SumCheck
open SharedCircuit CircuitEncoding DefinitionalCNF

theorem padded_zero (c : Circuit (Fin w)) {R : ℕ} (room : w+c.gates ≤ R) :
    total (sourceExpr c) [] R=0 ↔ ¬∃b, c.eval b=true := by
  have pos (bs : List Bool) (_ : bs.length=R) : 0≤atBits (sourceExpr c) [] bs := by
    rw [word_eval]; unfold bit; split <;> decide
  rw [total, count_zero _ _ pos]
  constructor
  · rintro no_ ⟨b, h⟩
    let z:=c.table.run (Op.value b)
    let bs:=List.ofFn (Fin.append b z)
    let full:=bs++List.replicate (R-(w+c.gates)) false
    have len : bs.length=w+c.gates := List.length_ofFn
    have whole : full.length=R := by simp only [full, List.length_append, List.length_replicate, len]; omega
    have data_ : assignment (fun i=>(ordinal i).val) full=Sum.elim b z := by
      rw [←row_at b z]
      funext i
      change (bs++_)[(ordinal i).val]?.getD false=bs[(ordinal i).val]?.getD false
      exact congrArg (fun h:Option Bool=>h.getD false) (List.getElem?_append_left (by rw [len];exact (ordinal i).isLt))
    have good : Holds (CircuitEncoding.formula c) (Sum.elim b z) := (CircuitEncoding.satisfies c b z).2 ⟨rfl,h⟩
    have sat := List.all_eq_true.mpr good
    have fail:=no_ full whole; rw [word_eval, data_, sat] at fail
    exact (by decide : bit true≠0) fail
  · intro bad bs _; rw [word_eval]; unfold bit
    split
    · next good =>
        let sol:=CircuitEncoding.solutionEquiv c ⟨_,List.all_eq_true.mp good⟩
        exact (bad ⟨sol.val,sol.property⟩).elim
    · rfl

open WilliamsTableau CircuitLanguages CircuitLanguages.Preparation CountCompiler ReductionLanguages
theorem raw (p : WilliamsHierarchy.Program) : ∃V : Verifier, ∃P : Decider, ∃o : Fin P.k, ∃A e : ℕ, ∀I : Instance,
    let z:=Fields.word I.source; let w:=I.h+I.d; let C:=ExactWidth.instance_ V z w
    Decoder.At P o (ExactWidth.request z w) (Fields.word (Code.write C)) (A*(z.1+w+2)^e) ∧
    (Code.write C).length≤A*(z.1+w+2)^e ∧ (sourceExpr C).degree ≤ 3*(4*C.gates+1) ∧
    ∀R : ℕ, w+C.gates≤R → (total (sourceExpr C) [] R=0 ↔ Valid (Fields.word I.x) (I.history p)) := by
  obtain ⟨V,P,o,A,e,build⟩ := WilliamsTableau.original p
  refine ⟨V,P,o,A,e,?_⟩; intro I
  obtain ⟨run_, budget, correct⟩ := build I
  exact ⟨run_, budget, source_degree _, fun _ room => (padded_zero _ room).trans correct⟩
end Paper7.WilliamsIKW.SumCheck
#print axioms Paper7.WilliamsIKW.SumCheck.raw

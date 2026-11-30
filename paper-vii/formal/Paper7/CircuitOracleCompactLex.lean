import Paper7.CircuitOracleCompactMarkCells
import Paper7.CircuitLanguageResidueHeaders

namespace Paper7.CircuitLanguages.Relativized.CompactWords
open FiniteThreshold

def Lex (x y : Fin B→Bool):Prop:=∃j,x j=false ∧ y j=true ∧ ∀i,i<j→x i=y i

theorem lex_succ (x y : Fin (B+1)→Bool):Lex x y↔
    (x 0=false ∧ y 0=true) ∨ (x 0=y 0 ∧ Lex (fun i=>x i.succ) (fun i=>y i.succ)):=by
  constructor
  · rintro ⟨j,a,b,prior⟩
    cases j using Fin.cases with
    | zero=>exact Or.inl ⟨a,b⟩
    | succ j=>exact Or.inr ⟨prior 0 (show (0:Fin (B+1))<j.succ by change 0<j.val+1;omega),j,a,b,fun i hi=>prior i.succ (Fin.succ_lt_succ_iff.mpr hi)⟩
  · rintro (⟨a,b⟩|⟨same,j,a,b,prior⟩)
    · exact ⟨0,a,b,fun i h=>(Fin.not_lt_zero i h).elim⟩
    · refine ⟨j.succ,a,b,?_⟩
      intro i
      cases i using Fin.cases with
      | zero=>exact fun _=>same
      | succ i=>exact fun h=>prior i (Fin.succ_lt_succ_iff.mp h)

theorem lex_numeric (x y : Fin B→Bool):Lex x y↔number x<number y:=by
  induction B with
  | zero=>exact ⟨fun h=>Fin.elim0 h.choose,fun h=>(Nat.lt_irrefl _ h).elim⟩
  | succ B ih=>
    rw [lex_succ,ih]
    have small:=number_lt (fun i : Fin B=>x i.succ)
    have other:=number_lt (fun i : Fin B=>y i.succ)
    cases a:x 0 <;>cases b:y 0 <;>
      simp [number,a,b] <;>omega

end Paper7.CircuitLanguages.Relativized.CompactWords
#print axioms Paper7.CircuitLanguages.Relativized.CompactWords.lex_numeric


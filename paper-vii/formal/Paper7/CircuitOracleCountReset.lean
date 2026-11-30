import Paper7.CircuitOracleCounterPadding

/-! Restore a reusable register bank after generating a full padded
address. Each register is cleared by walking its own head back to its
physical sentinel. A timed arithmetic run can add at most one per step. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CountReset
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

theorem growth {s z : Store α r} {c : Stmt α r} {t : ℕ} (run : Does c s t z) (i : Fin r) : z.reg i≤s.reg i+t := by
  induction run with
  | skip | emit=>simp
  | inc s j=>by_cases h : i=j <;> simp [update,h]
  | dec s j=>by_cases h : i=j <;> simp [update,h];omega
  | seq _ _ first second=>omega
  | yes _ _ ih=>omega
  | no _ _ ih=>omega
  | stop=>omega
  | again _ _ _ first second=>omega

def erase : List (Fin r)→Stmt α r
  | []=>.skip
  | j::rest=>.seq (clear j) (erase rest)

def cleaned (s : Store α r) (l : List (Fin r)) : Store α r := {s with reg:=fun i=>if i∈l then 0 else s.reg i}

theorem removed (s : Store α r) (l : List (Fin r)) (B : ℕ) (fit : ∀i,s.reg i≤B) :
    ∃t≤(2*B+1)*l.length+1,Does (erase l) s t (cleaned s l) := by
  induction l generalizing s with
  | nil=>
    have eq : cleaned s []=s := by cases s;simp [cleaned]
    exact ⟨1,by simp,eq ▸ Does.skip s⟩
  | cons j l ih=>
    let a := s.set j 0
    have bound (i : Fin r) : a.reg i≤B := by by_cases h : i=j <;> simp [a,Store.set,update,h,fit]
    obtain ⟨t,fee,path⟩ := ih a bound
    have result : cleaned a l=cleaned s (j::l) := by
      apply Store.extensional
      · intro i
        by_cases e : i=j <;> by_cases h : i∈l <;> simp [a,cleaned,Store.set,update,e,h]
      · rfl
    rw [result] at path
    refine ⟨_,?_,Does.seq (cleared s j) path⟩
    have small := fit j
    simp only [List.length_cons,Nat.mul_succ]
    omega

theorem cleared_bank (s : Store α r) (B : ℕ) (bound : ∀i,s.reg i≤B) :
    ∃t≤(2*B+1)*r+1,Does (erase (List.finRange r)) s t ⟨fun _=>0,s.out⟩ := by
  obtain ⟨t,lo,path⟩ := removed s (List.finRange r) B bound
  refine ⟨t,by simpa using lo,?_⟩
  simpa [cleaned] using path

end Paper7.CircuitLanguages.Relativized.Counter.CountReset
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CountReset.cleared_bank

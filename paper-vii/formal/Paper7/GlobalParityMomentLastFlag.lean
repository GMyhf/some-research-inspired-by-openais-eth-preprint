import Paper7.GlobalParityMomentPrepare
import Paper7.NativePhysicalStreamMap
import Paper7.NativeDfsFileAlgebra

/-! Decode the largest positive order carrying a true determinant flag.
Every boundary is found by reading the actual file, including order
zero when all tested orders have singular leading matrices. -/
namespace Paper7.GlobalParityMoment
open NativeDfsControl.Files NativeBinary NativePhysicalSlots.Stream PermissionBarePhysicalField PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
def lastTest:Rel 2:=.and
  (.or (.pure_ (.eq index (.constant 0))) (.read (index.minus (.constant 1))))
  (.not (.ex (.var 0) (.and (.not (.pure_ (less index index.up))) (.read index))))
def lastPlan:Plan 1:=select_ lastTest (many index true)
theorem last_holds (N j:ℕ) (m:ℤ→Bool):
    lastTest.holds (extend (fun _:Fin 1=>N) j) m (N+1) ↔
    (j=0 ∨ j-1<N+1 ∧ m (j-1:ℕ)=true) ∧ ¬∃u<N,j≤u ∧ u<N+1 ∧ m (u:ℕ)=true:=by
  simp only [lastTest,Rel.holds,less_,index_value,Term.lifted,Term.minus,Term.eval,Bin.eval,Test.holds,not_lt]
  rfl
theorem largest_file {α:Type} (flags:α→Word) (size:α→ℕ)
    (fits:∀x,size x≤(flags x).length)
    (above:∀x j,j<(flags x).length→memory (flags x) (j:ℕ)=true→j<size x)
    (peak:∀x,0<size x→memory (flags x) (size x-1:ℕ)=true):
    Prints flags (fun x=>tally (size x)):=by
  apply primitive _ _ lastPlan;intro x
  let b:=flags x;let n:=b.length;let c:=size x;let m:=memory b;let v:=fun _:Fin 1=>n
  have le:c≤n:=fits x
  have good:∀j<n+1,lastTest.holds (extend v j) m (n+1)↔j=c:=by
    intro j hj;rw [last_holds]
    constructor
    · rintro ⟨maybe,no⟩
      have jc:j≤c:=by
        rcases maybe with h|⟨_,h⟩
        · omega
        · by_cases zero:j=0
          · omega
          have small:j-1<n:=by omega
          have h':j-1<c:=above x _ small h
          omega
      by_contra eq
      have pos:0<c:=by omega
      exact no ⟨c-1,by omega,by omega,by omega,peak x pos⟩
    · rintro rfl;constructor
      · by_cases z:c=0
        · exact Or.inl z
        · exact Or.inr ⟨by omega,peak x (by omega)⟩
      · rintro ⟨u,hu,ju,_,one⟩;have small:=above x u hu one
        change u<c at small;omega
  change text_ (n+1) m (n+1) lastPlan v=tally c
  rw [lastPlan,selected_ _ _ _ _ _ c _ (by omega) good]
  exact many_ index true _ _ _ _ (by rw [index_value];omega)
#print axioms largest_file
end Paper7.GlobalParityMoment

import Paper7.CircuitOracleTaggedVerifier

/-! Original binary inputs, all potential witness lengths and the same
completed C5 oracle. The verifier physically reads a standard pair,
submits the tagged raw row, and has at most one accepted witness even
when candidates of arbitrary lengths are admitted. -/
namespace Paper7.CircuitLanguages.Relativized.UnaryStage
open Probes Counter

def checker (k : ℕ) := (Tagged.piece (Fields.natField k)).ask
def allowance (k n w : ℕ) := 2*n+w+2*(Fields.natField k).length+12

def output (a : Exponent) (k : ℕ) (x : ReductionLanguages.Input) (y : Fin w→Bool) :=
  (checker k).readout ((checker k).execute (oracle a) 0 ((checker k).initial (ReductionLanguages.pair x y)) (allowance k x.1 w))

theorem checked (a : Exponent) (k : ℕ) (x : ReductionLanguages.Input) (y : Fin w→Bool) :
    let M := checker k
    let z := M.execute (oracle a) 0 (M.initial (ReductionLanguages.pair x y)) (allowance k x.1 w)
    M.command z=.halt ∧ output a k x y=completed a (Fields.natField k++sourceWord x,List.ofFn y) := by
  let tag := Fields.natField k
  let M := checker k
  let input := ReductionLanguages.pair x y
  let bound := allowance k x.1 w
  let A := oracle a
  obtain ⟨t,cap,stopped,answer⟩ := Tagged.presented tag x y A
  have le : t≤bound := cap
  have same : M.execute A 0 (M.initial input) bound=M.execute A 0 (M.initial input) t := by
    calc
      _ = M.execute A 0 (M.initial input) (t+(bound-t)) := congrArg _ (Nat.add_sub_of_le le).symm
      _ = _ := by rw [Machine.execute_add];exact M.stays _ _ _ _ stopped
  change M.command (M.execute A 0 (M.initial input) bound)=.halt ∧
    M.readout (M.execute A 0 (M.initial input) bound)=_
  rw [same]
  exact ⟨stopped,answer.trans (Scheme.raw_bit ..)⟩

theorem input_clean (a : Exponent) (k : ℕ) (x : ReductionLanguages.Input) (y : Fin w→Bool)
    (yes : output a k x y=true) : (∀i,x.2 i=true) ∧ w=x.1^k := by
  rw [(checked a k x y).2] at yes
  obtain ⟨s,_,clean,width⟩ := tagged a k (sourceWord x) (List.ofFn y) yes
  have size : x.1=N a s := by simpa [sourceWord] using congrArg List.length clean
  refine ⟨?_,by simpa only [List.length_ofFn,←size] using width⟩
  intro i
  have mem : x.2 i∈sourceWord x := List.mem_ofFn.mpr ⟨i,rfl⟩
  rw [clean] at mem
  exact List.eq_of_mem_replicate mem

theorem language_iff (a : Exponent) (k : ℕ) (x : ReductionLanguages.Input) :
    language a k x ↔ ∃y : Fin (x.1^k)→Bool,output a k x y=true := by
  constructor
  · rintro ⟨unaryBits,y,yes⟩
    refine ⟨y,?_⟩
    have word : sourceWord x=List.replicate x.1 true := by simp [sourceWord,funext unaryBits]
    simpa only [(checked a k x y).2,word,oracle,Scheme.raw_bit,row] using yes
  · rintro ⟨y,yes⟩
    have unaryBits := (input_clean a k x y yes).1
    have word : sourceWord x=List.replicate x.1 true := by simp [sourceWord,funext unaryBits]
    refine ⟨unaryBits,y,?_⟩
    simpa only [oracle,Scheme.raw_bit,row,←word,(checked a k x y).2] using yes

theorem unambiguous (a : Exponent) (k : ℕ) (x : ReductionLanguages.Input)
    (y : Fin v→Bool) (z : Fin w→Bool) (first : output a k x y=true) (second : output a k x z=true) :
    List.ofFn y=List.ofFn z := by
  rw [(checked a k x y).2] at first
  rw [(checked a k x z).2] at second
  exact one_row a _ _ _ first second

end Paper7.CircuitLanguages.Relativized.UnaryStage
#print axioms Paper7.CircuitLanguages.Relativized.UnaryStage.language_iff
#print axioms Paper7.CircuitLanguages.Relativized.UnaryStage.unambiguous

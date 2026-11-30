import Paper7.CircuitOracleDerived
import Paper7.CircuitOracleThinRegime

/-! Original language time and exact output digit semantics in the
constructed oracle. A timebound is a real clock on every input. -/

namespace Paper7.CircuitLanguages.Relativized
open WordSimulation.MultiTape

def DecidesWithin (M : Machine q k) (A : Word→Bool) (L : ReductionLanguages.Language) (f : ℕ→ℕ) := ∀x,
  ∃t,t≤f x.1 ∧ M.command (M.execute A 0 (M.initial x) t)=.halt ∧
  (M.readout (M.execute A 0 (M.initial x) t)=true↔L x)

theorem Machine.execute_add (M : Machine q k) (A : Word→Bool) (C : Config q k 2) (e t s : ℕ) :
    M.execute A e C (t+s)=M.execute A (e+t) (M.execute A e C t) s := by
  induction t generalizing e C with
  | zero => simp [Machine.execute]
  | succ t ih =>
    rw [Nat.succ_add,Machine.execute,Machine.execute,ih]
    congr 1
    omega

def language (A : Word→Bool) (w : ℕ→ℕ) (x : ReductionLanguages.Input) :=
  ∃y : Fin (w x.1)→Bool,A (raw (List.ofFn x.2) (List.ofFn y))=true

namespace Stage
theorem exclusion {P : Scheme} (R : Regime P) (M : Machine q k) (f : ℕ→ℕ)
    (eventually : ∀ᶠn in Filter.atTop,f n≤R.T n) :
    ¬DecidesWithin M (P.oracle R.full) (language (P.oracle R.full) R.w) f := by
  intro decider
  obtain ⟨K,after⟩ := Filter.eventually_atTop.1 eventually
  obtain ⟨n,hn,i,bad⟩ := R.diagonal ⟨q,k,M⟩ K
  let x := input n i
  let A := P.oracle R.full
  obtain ⟨t,timing,halt,verdict⟩ := decider x
  have big : t≤R.T n := timing.trans (after n hn)
  have identity : M.execute A 0 (M.initial x) (R.T n)=M.execute A 0 (M.initial x) t := by
    rw [←Nat.add_sub_of_le big,M.execute_add,M.stays _ _ _ _ halt]
  apply bad
  change M.readout (M.execute A 0 (M.initial x) (R.T n))=_
  rw [identity]
  apply Bool.eq_iff_iff.mpr
  exact verdict.trans (row_iff P R.full n (R.w n) i).symm

end Stage
namespace Payload

def allDigits (growth : ℕ→ℕ) (A : Word→Bool) (m : Program) (x : Word) : Word :=
  List.ofFn (fun j : Fin (clock m x.length+1) => A (derived (pad growth) (request m (some j.val) x).word))

theorem exact_digits (growth : ℕ→ℕ) (r : Raw→Bool) (m : Program) (x : Word) :
    let A := (scheme growth).oracle r
    let C := m.2.2.1.count A 0 (m.2.2.1.main.initial (Fields.word x)) (clock m x.length)
    allDigits growth A m x=List.ofFn (fun j : Fin (clock m x.length+1) => C.testBit j.val) := by
  dsimp only [allDigits]
  congr 1
  funext j
  exact original growth r m (some j.val) x

theorem output_count (growth : ℕ→ℕ) (r : Raw→Bool) (m : Program) (x : Word) :
    let A := (scheme growth).oracle r
    let result := allDigits growth A m x
    (WordSimulation.bitWord result.get).toNat=m.2.2.1.count A 0 (m.2.2.1.main.initial (Fields.word x)) (clock m x.length) := by
  dsimp only
  let A := (scheme growth).oracle r
  let C := m.2.2.1.count A 0 (m.2.2.1.main.initial (Fields.word x)) (clock m x.length)
  have bound := m.2.2.1.count_bound A 0 (m.2.2.1.main.initial (Fields.word x)) (clock m x.length)
  have fit : C<2^(clock m x.length+1) := by
    change C≤2^clock m x.length at bound
    rw [pow_succ]
    have p := Nat.two_pow_pos (clock m x.length)
    omega
  let v := BitVec.ofNatLT C fit
  have bits := congrArg (fun s : ReductionLanguages.Input => (WordSimulation.bitWord s.2).toNat)
    (Fields.word_bits ⟨clock m x.length+1,WordSimulation.bits v⟩)
  rw [exact_digits]
  change (WordSimulation.bitWord (Fields.word (List.ofFn (fun j : Fin (clock m x.length+1) => C.testBit j.val))).2).toNat=C
  simpa only [Fields.bits,WordSimulation.bits,BitVec.getLsbD_ofNatLT,WordSimulation.bitWord_bits,BitVec.toNat_ofNatLT,v]
    using bits

end Payload
end Paper7.CircuitLanguages.Relativized
#print axioms Paper7.CircuitLanguages.Relativized.Stage.exclusion
#print axioms Paper7.CircuitLanguages.Relativized.Payload.output_count

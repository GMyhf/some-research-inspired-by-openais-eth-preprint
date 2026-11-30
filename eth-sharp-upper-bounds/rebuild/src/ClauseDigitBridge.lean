import ClauseCanonicalLookup
import DigitParts
import ClauseReverse

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files NativeBinary FinitePrecision
open SharpETH.GeneralSender.Radix
open SharpUpper.Canonical.Loop (Computes.selectEmpty)

def lowVal : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat+2*lowVal bs

theorem highIndex_reverse_num (bits : List Bool) :
    highIndex bits.reverse = lowVal bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    simp only [highIndex,stepValue,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,lowVal] at ih ⊢
    omega

private theorem read_num (xs : List Bool) :
    BitStream.readLow xs.length xs = some (lowVal xs, []) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.length_cons,BitStream.readLow,ih]
    cases b <;> rfl

theorem digit_index_num (d : PhysicalDigit) (fits : d.value/2<2^d.w) :
    lowVal d.index=d.value/2 := by
  have h := read_num d.index
  have e := BitStream.low_inverse d.w (d.value/2) fits []
  change BitStream.readLow d.w d.index = some (d.value/2,[]) at e
  rw [show d.index.length=d.w from NativeDfsLeaf.MaskFile.size _ _,e] at h
  exact congrArg Prod.fst (Option.some.inj h).symm

structure DigitClause (k : Nat) where
  n : Nat
  clauses : List (List {c : Nat // c/2<n})
  bound : ∀ C ∈ clauses, C.length ≤ k
  d : PhysicalDigit
  fits : lowVal d.index < clauses.length

def DigitClause.job {k} (s : DigitClause k) : ActualCanonicalAt k :=
  ⟨s.n,s.clauses,s.bound,s.d.index.reverse,by
    rw [highIndex_reverse_num]
    exact s.fits⟩

def DigitClause.source {k} (s : DigitClause k) :=
  pair (tally s.n) (pair s.d.raw s.job.table)

def DigitClause.result {k} (s : DigitClause k) :=
  if s.d.bit then s.job.clause.result else []

theorem actual_digit_clause (k : Nat) :
    Computes (DigitClause.source (k:=k)) (DigitClause.result (k:=k)) := by
  let src := DigitClause.source (k:=k)
  have raw := copy src
  have fields := raw.second.first.then_ (split_digit.reindex (DigitClause.d (k:=k)))
  have rev := fields.second.computes.then_
    (actual_reverse.reindex (fun s : DigitClause k=>s.d.index))
  have setup : Computes src (fun s=>s.job.input) :=
    raw.first.computes.both (rev.both raw.second.second.computes)
  have run := @Computes.then_ (DigitClause k) src (fun s=>s.job.input) (fun s=>s.job.clause.result)
    setup (@Computes.reindex (ActualCanonicalAt k) (DigitClause k) _ _
      (canonical_single_clause k) DigitClause.job)
  have tag := fields.first.then_ (substitute (fun s : DigitClause k=>[s.d.bit])
    (fun b=>if b then [true] else []))
  apply (SharpUpper.Canonical.Loop.Computes.selectEmpty tag.computes (constant src []).computes run).congr
  intro s
  cases h:s.d.bit <;> simp [DigitClause.result,h]

#print axioms digit_index_num
#print axioms actual_digit_clause
end SharpETH.GeneralSender.ClauseBank

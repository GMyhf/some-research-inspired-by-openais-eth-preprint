import RetainedFrameRun
import ClauseDigitBridge

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open SharpETH.GeneralSender.Radix (PhysicalDigit)
open NativeDfsLeaf.MaskFile (mask)
open SharpUpper.Canonical (rowRecords)

structure BankContext (k : Nat) where
  n : Nat
  w : Nat
  clauses : List (List {c : Nat // c/2<n})
  bound : ∀ C ∈ clauses, C.length ≤ k
  inhabitedBank : 0<clauses.length

def BankContext.table {k} (s : BankContext k) := rowRecords (s.clauses.map (List.map Subtype.val))
def BankContext.word {k} (s : BankContext k) := pair (tally (s.w+1)) (pair (tally s.n) s.table)
def BankContext.Digit {k} (s : BankContext k) :=
  {v : Nat // v<2^(s.w+1) ∧ v/2<s.clauses.length}

def BankContext.code {k} (s : BankContext k) (v : s.Digit) := mask (s.w+1) v.val
def BankContext.default {k} (s : BankContext k) : s.Digit :=
  ⟨0,⟨Nat.two_pow_pos _,by simpa using s.inhabitedBank⟩⟩

def BankContext.job {k} (s : BankContext k) (v : s.Digit) : DigitClause k :=
  ⟨s.n,s.clauses,s.bound,⟨s.w,v.val⟩,by
    rw [digit_index_num _ (by
      have h : v.val < 2^s.w*2 := (pow_succ (2:Nat) s.w) ▸ v.property.1
      change v.val/2<2^s.w
      omega)]
    exact v.property.2⟩
def BankContext.termWord {k} (s : BankContext k) (v : s.Digit) := (s.job v).result

theorem default_prints (k : Nat) :
    Prints (BankContext.word (k:=k)) (fun s=>s.code s.default) := by
  have base := copy (BankContext.word (k:=k))
  apply (base.first.then_ (substitute (fun s : BankContext k=>tally (s.w+1))
    (fun _=>[false]))).congr
  intro s
  simp [BankContext.code,BankContext.default,tally,← List.map_eq_flatMap,mask,NativeBinary.low_digits,List.replicate_succ]

theorem digit_with_context (k : Nat) :
    Computes (fun p : Σ s : BankContext k, s.Digit=>pair p.1.word (p.1.code p.2))
      (fun p=>p.1.termWord p.2) := by
  let src := fun p : Σ s : BankContext k, s.Digit=>pair p.1.word (p.1.code p.2)
  let job := fun p : Σ s : BankContext k, s.Digit=>p.1.job p.2
  have w := copy src
  have payload : Prints src (fun p=>(job p).source) :=
    w.first.second.first.both (w.second.both w.first.second.second)
  exact payload.computes.then_ (actual_digit_clause k |>.reindex job)

theorem actual_one_rank_row (k : Nat) :
    Computes (fun p : Σ s : BankContext k, List s.Digit=>pair p.1.word (serialInput p.1.code p.2))
      (fun p=>p.2.flatMap p.1.termWord) :=
  actual_retained_map (BankContext.word (k:=k)) BankContext.code BankContext.termWord
    BankContext.default (default_prints k) (digit_with_context k)

def BankContext.rankWord {k} (s : BankContext k) (words : List s.Digit) :=
  serialInput s.code words
def BankContext.frameRow {k} (s : BankContext k) (ds : List s.Digit) :=
  pair (ds.flatMap s.termWord) []

theorem actual_rank_history_bank (k : Nat) :
    Computes (fun p : Σ s : BankContext k, List (List s.Digit)=>pair p.1.word (serialInput p.1.rankWord p.2))
      (fun p=>p.2.flatMap p.1.frameRow) := by
  have default_ : Prints (BankContext.word (k:=k)) (fun s=>s.rankWord []) := constant _ []
  have row_ : Computes (fun p : Σ s : BankContext k, List s.Digit=>pair p.1.word (p.1.rankWord p.2))
      (fun p=>p.1.frameRow p.2) := (actual_one_rank_row k).both (constant _ []).computes
  exact actual_retained_map (BankContext.word (k:=k)) BankContext.rankWord BankContext.frameRow
    (fun _=>[]) default_ row_

#print axioms digit_with_context
#print axioms actual_one_rank_row
#print axioms actual_rank_history_bank
end SharpETH.GeneralSender.ClauseBank

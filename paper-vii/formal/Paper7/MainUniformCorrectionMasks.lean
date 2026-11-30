import Paper7.MainUniformCorrectionOriginal
import Paper7.MainUniformTupleCorrect

/-! Read the two interleaved bits of every original position. Deletions,
surviving touched positions, and the sign of the correction all come from
these physical bits, including the empty correction. -/
noncomputable section
namespace Paper7.MainUniform.Corrections
open NativeDfsControl NativeDfsControl.Files Numbers FilterRank UniformStream.Raster

theorem packed_at (s:List Symbol) (j:ℕ) (ok:j<s.length):
    (packed s)[2*j]?=some s[j].isSome ∧ (packed s)[2*j+1]?=some (decide (s[j]=some true)):=by
  induction s generalizing j with
  | nil=>simp at ok
  | cons a xs ih=>
    cases j with
    | zero=>cases a with
            | none=>exact ⟨rfl,rfl⟩
            | some b=>cases b <;>exact ⟨rfl,rfl⟩
    | succ j=>
      have t:=ih j (Nat.lt_of_succ_lt_succ ok)
      cases a with
      | none=>simpa only [packed,List.flatMap_cons,bits,List.cons_append,List.nil_append,Nat.mul_succ,List.getElem?_cons_succ,
          List.getElem_cons_succ,Nat.add_assoc] using t
      | some b=>simpa only [packed,List.flatMap_cons,bits,List.cons_append,List.nil_append,Nat.mul_succ,List.getElem?_cons_succ,
          List.getElem_cons_succ,Nat.add_assoc] using t

namespace Query
def letters (p:Query):List Symbol:=word p.n p.q p.r
def E (p:Query):Finset (Fin p.n):=touched p.letters
def D (p:Query):Finset (Fin p.n):=deleted p.letters
def T (p:Query):Finset (Fin p.n):=p.E\p.D
def negative (p:Query):Bool:=decide (p.D.card%2=1)
theorem member (p:Query) (v:Fin p.n):
    (packed p.letters)[2*v.val]?=some (decide (v∈p.E)) ∧ (packed p.letters)[2*v.val+1]?=some (decide (v∈p.D)):=by
  have live:v.val<p.letters.length:=(length_word ..).symm ▸ v.isLt
  simpa only [E,D,touched,deleted,Finset.mem_filter,Finset.mem_univ,true_and,symbolAt,List.getElem?_eq_getElem live,
    Option.getD_some,Bool.decide_coe] using packed_at p.letters v.val live
theorem included (p:Query):p.D⊆p.E:=cut _
theorem budget (p:Query):p.E.card≤p.q:=by
  have h:=valid_word _ _ _ p.live
  rw [←charged p.E p.D,E,D,letters,reconstruct _ (length_word ..)];exact h
abbrev Row:=Σp:Query,Fin p.n
def src (v:Row):Word:=pair v.1.file (tally v.2.val)
theorem before:Computes src (Query.file∘Sigma.fst):=(copy src).computes.first
theorem ix:N src (fun z=>z.2.val):=(copy src).computes.second
theorem read (b:Bool):Computes src (fun z=>[decide (z.2∈if b then z.1.D else z.1.E)]):=by
  let at_:=fun z:Row=>2*z.2.val+(if b then 1 else 0)
  have k:N src at_:=plus (Numbers.mul (const src 2) ix) (const src (if b then 1 else 0))
  have data:=before.then_ (unrank.reindex Sigma.fst)
  have size (z:Row):at_ z<(packed z.1.letters).length:=by
    rw [length_packed,letters,length_word];unfold at_;have h:=z.2.isLt;cases b <;>simp
    omega
  apply (read_bit src at_ (fun z=>packed z.1.letters) (NativeValueOracle.Capped.totalize k) (NativeValueOracle.Capped.totalize data) size).computes.congr
  intro z;dsimp only;cases b with
  | false=>simp only [at_,Bool.false_eq_true,if_false,Nat.add_zero,(z.1.member z.2).1,Option.getD_some]
  | true=>simp only [at_,if_true,(z.1.member z.2).2,Option.getD_some]

theorem eMask:Computes file (fun p=>RowArgument.Query.mask p.E):=Characters.physical_bits file Query.n
  (fun p v=>decide (v∈p.E)) Query.rows (copy file).computes.first (read false)
theorem dMask:Computes file (fun p=>RowArgument.Query.mask p.D):=Characters.physical_bits file Query.n
  (fun p v=>decide (v∈p.D)) Query.rows (copy file).computes.first (read true)
theorem tMask:Computes file (fun p=>RowArgument.Query.mask p.T):=by
  apply Characters.physical_bits file Query.n (fun p v=>decide (v∈p.T)) Query.rows (copy file).computes.first
  apply (Loops.choose (read true) (constant src [false]).computes (read false)).congr
  intro z;dsimp only [T];by_cases h:z.2∈z.1.D <;>simp [h]
theorem countD:N file (fun p=>p.D.card):=by
  have n:N file Query.n:=(copy file).computes.first
  apply (ScanEntries.amount file Query.n (fun p v=>decide (v∈p.D)) n dMask).congr
  intro p;apply congrArg tally;apply congrArg Finset.card;ext i;simp [FilterRank.active]
theorem neg_:Computes file (fun p=>[p.negative]):=
  equals (rem_ countD (const file 2) (fun _=>by decide)) (const file 1)
end Query
end Paper7.MainUniform.Corrections
#print axioms Paper7.MainUniform.Corrections.Query.tMask
#print axioms Paper7.MainUniform.Corrections.Query.neg_

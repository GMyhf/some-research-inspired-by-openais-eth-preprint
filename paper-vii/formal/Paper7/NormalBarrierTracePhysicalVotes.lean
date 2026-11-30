import Paper7.NormalBarrierTracePhysicalSliceFile
import Paper7.NormalBarrierTraceMajority

/-! Two monotone binary counts implement cancellation. Their difference
is the usual majority score. A separately stored bit detects every
nonempty slice for the weaker affine-flat decision promise. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Voting
open QuadraticVerifier QuotientRecovery.BinaryBasis RankReduction.Tape
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitEncoding
structure Registers where
  candidate:ℕ
  up:ℕ
  down:ℕ
  seen:Bool
def start:Registers:=⟨0,0,0,false⟩
def takeVote (r:Registers) (v:ℕ):Registers:=
  let tied:=r.up=r.down
  let match_:=r.candidate=v
  ⟨if tied then v else r.candidate, if tied ∨ match_ then r.up+1 else r.up,
    if tied ∨ match_ then r.down else r.down+1,r.seen || decide (0<v)⟩
def score (r:Registers):ℕ×ℕ:=(r.candidate,r.up-r.down)
def prefixes (values:ℕ→ℕ):ℕ→Registers
  | 0=>start
  | j+1=>takeVote (prefixes values j) (values j)

theorem totals (r:Registers) (v:ℕ) (h:r.down≤r.up):
    (takeVote r v).up+(takeVote r v).down=r.up+r.down+1 ∧ (takeVote r v).down≤(takeVote r v).up:=by
  by_cases t:r.up=r.down <;>by_cases eq:r.candidate=v <;>simp [takeVote,t,eq] <;>omega
theorem score_next (r:Registers) (v:ℕ) (h:r.down≤r.up):
    score (takeVote r v)=Stream.next (score r) v:=by
  by_cases t:r.up=r.down
  · simp [takeVote,score,Stream.next,t]
  · have pos:r.up-r.down≠0:=by omega
    by_cases eq:r.candidate=v <;>simp [takeVote,score,Stream.next,t,pos,eq] <;>omega
theorem bounds (v:ℕ→ℕ) (B j:ℕ) (bounded:∀i,v i≤B):
    let r:=prefixes v j
    r.down≤r.up ∧ r.up+r.down=j ∧ r.candidate≤B:=by
  induction j with
  | zero=>exact ⟨le_rfl,rfl,Nat.zero_le _⟩
  | succ j ih=>
    let r:=prefixes v j
    have h:r.down≤r.up ∧ r.up+r.down=j ∧ r.candidate≤B:=ih
    have t:=totals r (v j) h.1
    refine ⟨t.2,by change (takeVote r (v j)).up+(takeVote r (v j)).down=j+1;rw [t.1,h.2.1],?_⟩
    change (if r.up=r.down then v j else r.candidate)≤B
    split <;>first|exact bounded j|exact h.2.2
theorem prefix_score (v:ℕ→ℕ) (B j:ℕ) (bounded:∀i,v i≤B):
    score (prefixes v j)=((List.range j).map v).foldl Stream.next (0,0):=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [prefixes,score_next _ _ (bounds v B j bounded).1,ih,List.range_succ,List.map_append,List.foldl_append]
    rfl
theorem any_seen (v:ℕ→ℕ) (j:ℕ):(prefixes v j).seen=true ↔ ∃i<j,0<v i:=by
  induction j with
  | zero=>simp [prefixes,start]
  | succ j ih=>
    change ((prefixes v j).seen || decide (0<v j))=true ↔ _
    rw [Bool.or_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro (⟨i,lt,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨j,by omega,h⟩
    · rintro ⟨i,lt,h⟩;by_cases eq:i=j
      · exact Or.inr (eq ▸ h)
      · exact Or.inl ⟨i,by omega,h⟩

structure Problem where
  d:ℕ
  w:ℕ
  C:Circuit (Fin w)
  m:Row (d+1)
def k (a:Problem):=a.d+1
def slice_ (a:Problem) (j:ℕ):Slice.Context:=⟨a.d,a.w,a.C,a.m,ModulusScan.digits (k a) j⟩
def values (a:Problem) (j:ℕ):=Slice.value (slice_ a j)
theorem limited (a:Problem) (j:ℕ):values a j≤2^k a:=Slice.count_le .. 
def header (a:Problem):Word:=Files.pair (ExplicitFile.word a.C) (Files.pair (tally a.w) (RawTape.bits a.m))
def stored (w:ℕ) (r:Registers):Word:=Files.pair [r.seen] (Files.pair (mask w r.candidate) (Files.pair (mask w r.up) (mask w r.down)))
def state (a:Problem) (j:ℕ):Word:=Files.pair (header a) (Files.pair (mask (k a) j) (stored (k a+1) (prefixes (values a) j)))
end Paper7.NormalBarrier.BinaryModulus.Physical.Voting
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Voting.prefix_score
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Voting.any_seen


import Paper7.NormalBarrierSparseWalshCITapeRankMachine
import Paper7.NormalBarrierSparseWalshCIAccumulator

/-! The original circuit yields the real first set of checked sparse
updates. The range hypothesis of the generic signed vector worker
follows from the circuit's Walsh norm, including at width zero. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.RankRow
open QuadraticVerifier QuotientRecovery TraceSlices WalshTape Storage Condenser TapeSeed MomentRows VectorRows GuessRow
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation

def indexOf {p:Origin}:Option (Fin p.v)→Fin (masks p)
  | none=>clear p
  | some j=>j.succ
def view {t:ℕ} (b:VectorRows.Bank t):Decoding.Data (Fin (seeds b.p t)) (X (b.p.B t)) b.p.v:=
  fun s f x=>b.val (s,indexOf f,(numbered _).symm x)
theorem reading {t:ℕ} (c:Case t) (q:Bin c.origin t):
    guess_ (c.job q)=Decoding.readGuess (view c.b) q.1 (numbered _ q.2) := by
  simp only [Decoding.readGuess,view,Equiv.symm_apply_apply];rfl
theorem retained {t:ℕ} (c:Case t) (s:Fin (seeds c.origin t)):
    (((RankLayout.row c.weight s).take (2*c.origin.k)).map (numbered (c.origin.B t)))=
    Decoder.chosenBins (view c.b) s c.origin.k := by
  rw [List.map_take,Decoder.chosenBins];apply congrArg (List.take _)
  unfold RankLayout.row Largest.sorted addresses
  rw [List.ofFn_eq_map];apply List.map_mergeSort;intro a _ b _
  simp only [view,Equiv.symm_apply_apply];rfl

theorem bucket_bound {D U:Type}  (H:D→X w→U) (x:X w→ℤ) (s:D) (f:Option (Fin w)) (j:U):
    |Decoding.observed H x s f j|≤Decoding.l1 x := by
  classical
  change |∑i,if H s i=j then Decoding.select f x i else 0|≤∑i,|x i|
  apply (Finset.abs_sum_le_sum_abs ..).trans;apply Finset.sum_le_sum;intro i _
  by_cases eq_:H s i=j
  · rw [if_pos eq_];exact Decoding.selected_abs f x i
  · rw [if_neg eq_,abs_zero];exact abs_nonneg _

theorem fits_norm {p:Origin} {t:ℕ} {z:ℤ} (bound:|z|≤(2:ℤ)^(p.v+p.v+2)):z.natAbs<2^(K p t) := by
  have a:z.natAbs≤2^(p.v+p.v+2):=by rw [Int.abs_eq_natAbs] at bound;exact_mod_cast bound
  exact a.trans_lt (Nat.pow_lt_pow_right (by decide) (by dsimp [K];omega))
theorem original_fit {t:ℕ} (p:Origin) (q:Bin p t) (f:Fin (masks p)):
    ((observed p t).vector q f).natAbs<2^(K p t) := by
  have h:=bucket_bound (fun s x=>maps (p.lib t) s x) (target p.c) q.1 (flagAt f) (Coordinates.big (p.B t) q.2.val)
  have cap:Decoding.l1 (target p.c)≤(2:ℤ)^(p.v+p.v):=Decoder.bounded_norm _ p.v (walsh_bound _)
  apply fits_norm
  exact (h.trans cap).trans (pow_le_pow_right₀ (by decide) (by omega))
def original (p:Origin) (t:ℕ):Case t:=⟨observed p t,original_fit p⟩
theorem proposal_stage (t:ℕ) (tp:0<t):
    LinearPipeline.Stage Origin.source (fun p=>(observed p t).output) (fun p=>(original p t).answer) := by
  obtain ⟨D,o,A,e,run⟩:=selected t tp
  exact ⟨D,o,A,e,fun p=>run (original p t)⟩
theorem original_proposals (t:ℕ) (tp:0<t):
    LinearPipeline.Fast Origin.source (fun p=>(original p t).answer) (fun p=>2^(p.B t)) :=
  LinearPipeline.compose (src:=Origin.source) (x:=fun p=>(observed p t).output) (y:=fun p=>(original p t).answer)
    (N:=fun p=>2^(p.B t)) (fun _=>Nat.two_pow_pos _) (original_vectors t tp) (proposal_stage t tp)

end Paper7.NormalBarrier.SparseWalshCI.RankRow
#print axioms Paper7.NormalBarrier.SparseWalshCI.RankRow.original_proposals


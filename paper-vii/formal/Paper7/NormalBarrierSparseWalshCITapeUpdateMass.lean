import Paper7.NormalBarrierSparseWalshCITapeFirstProposals
import Paper7.NormalBarrierSparseWalshCITapeScalarRows

/-! The checked gain records of a physical ranked row represent exactly
the original CI estimate, frequency by frequency. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.RankRow
open QuadraticVerifier QuotientRecovery TraceSlices WalshTape Storage Condenser TapeSeed MomentRows VectorRows GuessRow
open NativeDfsControl NativeDfsControl.Files NativeBinary
open scoped Classical BigOperators

def H (p:Origin) (t:ℕ) (s:Fin (seeds p t)) (x:X p.v):=maps (p.lib t) s x
def picked {t:ℕ} (c:Case t) (s:Fin (seeds c.origin t)):=((RankLayout.row c.weight s).take (2*c.origin.k))
def updates {t:ℕ} (c:Case t) (s:Fin (seeds c.origin t)):List (X c.origin.v×ℤ):=
  (picked c s).map (fun i=>(guess_ (c.job (s,i)),gain (c.job (s,i))))
def guessAt {t:ℕ} (c:Case t) (s:Fin (seeds c.origin t)):=Decoding.readGuess (view c.b) s
def pay {t:ℕ} (c:Case t) (s:Fin (seeds c.origin t)) (j:X (c.origin.B t)):=
  if H c.origin t s (guessAt c s j)=j then view c.b s none j else 0
theorem reads_gain {t:ℕ} (c:Case t) (s:Fin (seeds c.origin t)) (i:Fin (2^(c.origin.B t))):
    gain (c.job (s,i))=pay c s (numbered _ i) := by
  have test:HashGrid.bin (GuessRow.query (c.job (s,i)))=i↔H c.origin t s (guessAt c s (numbered _ i))=numbered _ i:=by
    change (numbered _).symm (H c.origin t s (guess_ (c.job (s,i))))=i↔_
    rw [Equiv.symm_apply_eq,reading];rfl
  rw [gain,pay];apply if_congr test
  · simp only [view,Equiv.symm_apply_apply];rfl
  · simp
theorem read_updates {t:ℕ} (c:Case t) (s:Fin (seeds c.origin t)) (x:X c.origin.v):
    KeyedSums.sum_ x (updates c s)=Decoding.readUpdate (H c.origin t) (view c.b) s (addresses (c.origin.B t)) (2*c.origin.k) x := by
  let w:=c.origin.v;let b:=c.origin.B t;let g:=guessAt c s
  let bins:=Decoder.chosenBins (view c.b) s c.origin.k
  let f:=fun j:X b=>if g j=x then pay c s j else 0
  have arr:(picked c s).map (numbered b)=bins:=retained c s
  have mass:KeyedSums.sum_ x (updates c s)=(bins.map f).sum:=by
    rw [←arr,KeyedSums.sum_,updates,List.map_map,List.map_map]
    apply congrArg List.sum;apply List.map_congr_left;intro i _
    simp only [Function.comp_apply,reads_gain,reading];rfl
  have eq_:=Decoder.candidate_read (H c.origin t) (view c.b) s c.origin.k (.empty:Trie.Tree w) x
  rw [Decoder.candidate,Trie.read_many,Trie.read_empty,zero_add,zero_add] at eq_
  exact mass.trans eq_

end Paper7.NormalBarrier.SparseWalshCI.RankRow
#print axioms Paper7.NormalBarrier.SparseWalshCI.RankRow.read_updates


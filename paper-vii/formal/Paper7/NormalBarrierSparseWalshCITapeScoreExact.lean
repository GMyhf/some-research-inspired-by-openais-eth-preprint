import Paper7.NormalBarrierSparseWalshCITapeScoreWords

/-! The integers used for trial comparison are the sum over all seeds
and all bins of the absolute unmasked residual. Integer range follows
from the original Walsh norm and the current reconstruction invariant. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.ScoreWords
open QuadraticVerifier QuotientRecovery TraceSlices WalshTape Storage Condenser TapeSeed MomentRows GuessRow RankRow
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform MainUniform.Numbers
open CircuitLanguages CircuitLanguages.Preparation ScoringRows SparseRounds
open scoped Classical BigOperators
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

def residual (m:Model) (t:ℕ) (s:Fin (seeds m.p t)) (x:X m.p.v):=target m.p.c x-m.trial t s x
def tallyScore (m:Model) (t:ℕ) (s:Fin (seeds m.p t)):=Decoding.l1 (Decoding.sketch (H m.p t) (residual m t s))
theorem weight_eq {p:Origin} {t:ℕ} (a:Coord p t) (z:ℤ):weight a z=(if a.2.2.1=clear p then |z| else 0) := by
  by_cases eq_:a.2.2.1=clear p
  · have zero:a.2.2.1.val=0:=congrArg Fin.val eq_;rw [weight,if_pos zero,if_pos eq_,Int.natCast_natAbs]
  · have ne:a.2.2.1.val≠0:=fun e=>eq_ (Fin.ext e);simp [weight,eq_,ne]
theorem subtotal (m:Model) (t:ℕ) (s:Fin (seeds m.p t)):
    amount m t s=∑j:Fin (seeds m.p t),∑b:Fin (2^(m.p.B t)),|(evaluating m t).err (s,j,clear m.p,b)| := by
  let i:=evaluating m t
  have uniq:i.keys.Nodup:=KeyedSums.unique ..
  have full_:i.keys.toFinset=Finset.univ:=by ext a;simp [show a∈i.keys from ScoringRows.full i.b i.xs a]
  unfold amount KeyedSums.sum_ weights;rw [List.map_map]
  change (i.keys.map (fun a=>if a.1=s then weight a (i.err a) else 0)).sum=_
  rw [←List.sum_toFinset _ uniq,full_]
  simp only [Fintype.sum_prod_type,weight_eq,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  apply Finset.sum_congr rfl;intro j _;rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro b _
  refine (Finset.sum_eq_single (clear i.origin) (fun f _ ne=>if_neg ne) (fun h=>(h (Finset.mem_univ _)).elim)).trans (if_pos rfl)
theorem actual (m:Model) (t:ℕ) (s:Fin (seeds m.p t)):amount m t s=tallyScore m t s := by
  rw [subtotal];unfold tallyScore Decoding.l1
  rw [Fintype.sum_prod_type];apply Finset.sum_congr rfl;intro j _
  let g:=fun b:X (m.p.B t)=>|Decoding.binsum (H m.p t j) (residual m t s) b|
  calc
    _=∑b:Fin (2^(m.p.B t)),g (numbered (m.p.B t) b):=by
      apply Finset.sum_congr rfl;intro b _;rw [trial_residual];rfl
    _=∑b:X (m.p.B t),g b:=Equiv.sum_comp (numbered (m.p.B t)) g
theorem nonnegative (m:Model) (t:ℕ) (s:Fin (seeds m.p t)):0≤amount m t s:=by
  rw [actual];exact Finset.sum_nonneg (fun _ _=>abs_nonneg _)
theorem room (m:Model) (t:ℕ) (s:Fin (seeds m.p t)):(amount m t s).natAbs<2^(R m.p t) := by
  let x:=target m.p.c;let y:=ModelProjection.read m.xs
  have v:Decoding.l1 x≤M m.p:=Decoder.bounded_norm _ m.p.v (walsh_bound _)
  have trial:Decoding.l1 (m.trial t s)≤Decoding.l1 x+2*Decoding.dist x y:=Decoding.trial_norm _ _ _ _ _ _
  have d:Decoding.dist x y≤M m.p:=m.near
  have e:=Decoding.sub_norm x (m.trial t s)
  have err:Decoding.l1 (residual m t s)≤4*M m.p:=by change Decoding.dist x (m.trial t s)≤_;omega
  have up:=Decoding.upper (H m.p t) (residual m t s)
  have price:amount m t s≤(seeds m.p t:ℤ)*(4*M m.p):=by
    rw [actual];apply up.trans;simpa only [Fintype.card_fin] using mul_le_mul_of_nonneg_left err (by positivity:(0:ℤ)≤seeds m.p t)
  have power:(seeds m.p t:ℤ)*(4*M m.p)=2^(m.p.degree t+(m.p.v+m.p.v)+2):=by
    dsimp only [MomentRows.seeds,M,Origin.degree];push_cast;rw [pow_add,pow_add];ring
  rw [power] at price
  have vz:((amount m t s).natAbs:ℤ)=amount m t s:=by rw [Int.natCast_natAbs,abs_of_nonneg (nonnegative m t s)]
  have natural:(amount m t s).natAbs≤2^(m.p.degree t+(m.p.v+m.p.v)+2):=by rw [←vz] at price;exact_mod_cast price
  exact natural.trans_lt (Nat.pow_lt_pow_right (by decide) (by dsimp only [R];omega))
end Paper7.NormalBarrier.SparseWalshCI.ScoreWords
#print axioms Paper7.NormalBarrier.SparseWalshCI.ScoreWords.actual
#print axioms Paper7.NormalBarrier.SparseWalshCI.ScoreWords.room


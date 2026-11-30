import Paper7.NormalBarrierSparseWalshCITapeResidualRows
import Paper7.NormalBarrierSparseWalshCITapeBaselineRows

/-! The model used between iterations is a list of sparse coefficient
records. Its residual bound follows along the contraction induction
and supplies the sign-bit guarantee for the actual ranking machine. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.SparseRounds
open QuadraticVerifier QuotientRecovery TraceSlices WalshTape Storage Condenser TapeSeed MomentRows VectorRows GuessRow RankRow
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation
open MainUniform MainUniform.Numbers ModelProjection
open scoped BigOperators Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 1300000

def M (p:Origin):ℤ:=2^(p.v+p.v)
structure Model where
  p:Origin
  xs:Entries p
  positive:0<p.s
  near:Decoding.dist (target p.c) (ModelProjection.read xs)≤M p
  short:xs.length≤p.k
def Model.source (m:Model):=m.p.source
def Model.state (m:Model) (t:ℕ):ResidualRows.State t:=⟨VectorRows.observed m.p t,m.xs⟩
def Model.input (m:Model) (t:ℕ):=(m.state t).input
def Model.signal (m:Model):=fun i=>target m.p.c i-ModelProjection.read m.xs i
def Model.residual (m:Model) (t:ℕ):=(m.state t).output
theorem original_value {p:Origin} {t:ℕ} (a:Loc p t):locVal a=census (target p.c) a:=by
  change Decoding.observed (H p t) (target p.c) a.1 (flagAt a.2.1) (Coordinates.big (p.B t) a.2.2.val)=
    Decoding.observed (H p t) (target p.c) a.1 (flagAt a.2.1) (numbered (p.B t) a.2.2)
  rw [Recovered.numbered_big]
theorem residual_value (m:Model) (t:ℕ) (a:Loc m.p t):(m.residual t).val a=census m.signal a := by
  change locVal a-census (ModelProjection.read m.xs) a=census _ a
  rw [original_value];exact (congrFun (congrFun (congrFun (Decoding.observed_sub (H m.p t) (target m.p.c) (ModelProjection.read m.xs)) a.1) (flagAt a.2.1)) (numbered (m.p.B t) a.2.2)).symm
theorem rank_fit (m:Model) (t:ℕ) (q:Bin m.p t) (f:Fin (masks m.p)):
    ((m.residual t).vector q f).natAbs<2^(K m.p t) := by
  change ((m.residual t).val (lift_ q f)).natAbs<_
  rw [residual_value];apply fits_norm
  have bound:=bucket_bound (H m.p t) m.signal q.1 (flagAt f) (numbered (m.p.B t) q.2)
  have d:Decoding.l1 m.signal≤M m.p:=m.near
  exact (bound.trans d).trans (pow_le_pow_right₀ (by decide) (by omega))
def Model.rank (m:Model) (t:ℕ):Case t:=⟨m.residual t,rank_fit m t⟩
theorem view_eq (m:Model) (t:ℕ):view (m.residual t)=Decoding.observed (H m.p t) m.signal := by
  funext s f j
  change (m.residual t).val (s,indexOf f,(numbered (m.p.B t)).symm j)=_
  rw [residual_value];unfold census
  rw [Equiv.apply_symm_apply];cases f <;>rfl
def Model.increments (m:Model) (t:ℕ):List (TrialRows.Key m.p t×ℤ):=TrialRows.extra (m.rank t)
def Model.bag (m:Model) (t:ℕ):List (TrialRows.Key m.p t×ℤ):=TrialRows.baseline t m.xs++m.increments t
def Model.value (m:Model) (t:ℕ) (i:TrialRows.Key m.p t):=KeyedSums.sum_ i (m.bag t)
def Model.keys (m:Model) (t:ℕ):=KeyedSums.keys (TrialRows.code m.p t) (m.bag t)
def Model.candidates (m:Model) (t:ℕ):=(m.keys t).map (fun i=>(i,m.value t i))
def Model.trial (m:Model) (t:ℕ) (s:Fin (seeds m.p t)):=Decoding.proposal (H m.p t) m.p.k (addresses (m.p.B t))
  (target m.p.c) (ModelProjection.read m.xs) s
theorem value_eq (m:Model) (t:ℕ) (s:Fin (seeds m.p t)) (x:X m.p.v):m.value t (s,x)=m.trial t s x := by
  have eq_:=TrialRows.represents (m.rank t) m.xs s x
  change m.value t (s,x)=KeyedSums.sum_ x m.xs+Decoding.readUpdate (H m.p t) (view (m.residual t)) s (addresses (m.p.B t)) (2*m.p.k) x at eq_
  rw [view_eq] at eq_;exact eq_
theorem valid_ (m:Model):0<m.p.k:=lt_min m.positive (Nat.two_pow_pos _)
theorem nonempty (m:Model) (t:ℕ):m.bag t≠[] := by
  let s:Fin (seeds m.p t):=⟨0,Nat.two_pow_pos _⟩
  let f:=fun i:Fin (2^(m.p.B t))=>(m.rank t).weight (s,i)
  have n:0<(picked (m.rank t) s).length:=by
    change 0<((Largest.sorted f (List.finRange _)).take (2*m.p.k)).length
    rw [List.length_take,(Largest.perm f _).length_eq,List.length_finRange]
    exact lt_min (Nat.mul_pos (by decide) (valid_ m)) (Nat.two_pow_pos _)
  obtain ⟨i,inside⟩:=List.exists_mem_of_length_pos n
  let v:=(guess_ ((m.rank t).job (s,i)),gain ((m.rank t).job (s,i)))
  have exists_:TrialRows.trial s v∈m.bag t:=List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨s,List.mem_finRange s,List.mem_map_of_mem (List.mem_map_of_mem inside)⟩)
  intro h;rw [h] at exists_;exact List.not_mem_nil exists_

end Paper7.NormalBarrier.SparseWalshCI.SparseRounds
#print axioms Paper7.NormalBarrier.SparseWalshCI.SparseRounds.value_eq


import Paper7.NormalBarrierSparseWalshCITapeTrimSemantics
import Paper7.NormalBarrierSparseWalshCITapeRoundVolume

/-! Apply the CI contraction inequality to the very seed selected and
the very coefficient order emitted by the ordinary sorting passes. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.PhysicalRounds
open QuadraticVerifier QuotientRecovery Storage Condenser TapeSeed MomentRows RankRow SparseRounds ModelProjection
open NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open scoped Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

def Sparse (p:Origin):Prop:=(Decoding.support (target p.c)).card≤p.k
structure Problem where
  p:Origin
  positive:0<p.s
  promise:(TraceSlices.spectrum (predicate p.c)).card≤p.s
theorem Problem.sparse (a:Problem):Sparse a.p := by
  apply le_min
  · change (SparseWalshCI.support (extended (predicate a.p.c))).card≤a.p.s
    rw [prepared_card];exact a.promise
  · exact (Finset.card_le_univ _).trans_eq (card_cube _)
theorem size (m:Model):(Decoding.support (ModelProjection.read m.xs)).card≤m.p.k := by
  have keep:Decoding.support (ModelProjection.read m.xs)⊆(m.xs.map Prod.fst).toFinset:=by
    intro x hit;apply List.mem_toFinset.mpr
    by_contra absent;exact (Finset.mem_filter.mp hit).2 (KeyedSums.absent x m.xs absent)
  exact (Finset.card_le_card keep).trans ((List.toFinset_card_le _).trans (by simpa only [List.length_map] using m.short))
theorem unique_chosen (m:Model) (t:ℕ):(TrimRows.chosen m t).xs.Nodup:=SurvivingRows.nodup m t _
theorem unique_order (m:Model) (t:ℕ):(TrimRows.chosen m t).order.Nodup:=(TypedSort.perm _ _ _).nodup_iff.mpr (unique_chosen m t)
theorem covers (m:Model) (t:ℕ):Decoding.support (m.trial t (ScoreWinner.winner m t))⊆(TrimRows.chosen m t).order.toFinset:=by
  intro x hx;apply List.mem_toFinset.mpr
  apply (TypedSort.perm _ _ _).mem_iff.mpr
  exact List.mem_toFinset.mp (SurvivingRows.covering m t _ hx)
attribute [local irreducible] ScoreWinner.winner Model.candidates Model.bag MomentRows.locVal
theorem contract {w d b:ℕ} (h:Fin d→X w→X b) (k loss:ℕ) (ld:128*loss≤d)
    (exp:∀S:Finset (X w),S.card≤4*k→(d-loss)*S.card≤(visited h S).card)
    (x y:X w→ℤ) (sx:(Decoding.support x).card≤k) (sy:(Decoding.support y).card≤k)
    (s:Fin d) (win:∀i,Decoding.proposedScore h k (addresses b) x y s≤Decoding.proposedScore h k (addresses b) x y i)
    (keys:List (X w)) (un:keys.Nodup) (rep:∀i∈Decoding.support (Decoding.proposal h k (addresses b) x y s),i∈keys):
    2*Decoding.dist x (Decoding.pruned k keys (Decoding.proposal h k (addresses b) x y s))≤Decoding.dist x y:=by
  letI : Nonempty (Fin d):=⟨s⟩
  letI : DecidableEq (X w):=Classical.decEq _
  letI : DecidableEq (X b):=Classical.decEq _
  have hfull:(addresses b).toFinset=Finset.univ:=by ext i;simp [addresses,(numbered b).surjective i]
  have hc:Decoding.support (Decoding.proposal h k (addresses b) x y s)⊆keys.toFinset:=fun i hi=>List.mem_toFinset.mpr (rep i hi)
  have bound:=Decoding.contraction h k loss (by simpa only [Fintype.card_fin] using ld)
    (by simpa only [Fintype.card_fin] using exp) (addresses b) (address_unique _) hfull x y sy
    (Decoding.support x) sx s win keys un hc
  simpa only [Decoder.tail_zero,mul_zero,add_zero] using bound
theorem decrease (m:Model) (t:ℕ) (tp:0<t) (sp:Sparse m.p):
    2*Decoding.dist (target m.p.c) (ModelProjection.read (TrimRows.chosen m t).entries)≤
    Decoding.dist (target m.p.c) (ModelProjection.read m.xs) := by
  obtain ⟨loss,ld,expand⟩:=TapeSeed.expanded m.p t tp m.positive
  have rep (i:X m.p.v) (hi:i∈Decoding.support (m.trial t (ScoreWinner.winner m t))):i∈(TrimRows.chosen m t).order:=List.mem_toFinset.mp (covers m t hi)
  have bound:=contract (w:=m.p.v) (d:=MomentRows.seeds m.p t) (b:=m.p.B t) (H m.p t) m.p.k loss ld expand
    (target m.p.c) (ModelProjection.read m.xs) sp (size m) (ScoreWinner.winner m t)
    (ScoreWinner.by_score m t) (TrimRows.chosen m t).order (unique_order m t) rep
  have eq_:ModelProjection.read (TrimRows.chosen m t).entries=Decoding.pruned m.p.k (TrimRows.chosen m t).order (m.trial t (ScoreWinner.winner m t)):=TrimRows.represents _ (unique_chosen m t)
  exact (congrArg (fun z=>2*Decoding.dist (target m.p.c) z) eq_).le.trans bound

structure Approx (p:Origin) where
  xs:Entries p
  near:Decoding.dist (target p.c) (ModelProjection.read xs)≤M p
  short:xs.length≤p.k
  unique:(xs.map Prod.fst).Nodup
def Approx.model {p:Origin} (u:Approx p) (hp:0<p.s):Model:=⟨p,u.xs,hp,u.near,u.short⟩
def zero (p:Origin):Approx p:=⟨[],by
  have cap:=Decoder.bounded_norm (target p.c) p.v (walsh_bound _)
  change Decoding.l1 (fun i=>target p.c i-(0:ℤ))≤M p
  simpa only [sub_zero] using cap,Nat.zero_le _,List.nodup_nil⟩
def advance (a:Problem) (t:ℕ) (tp:0<t) (u:Approx a.p):Approx a.p:=
  let m:=u.model a.positive
  let c:=TrimRows.chosen m t
  ⟨c.entries,by
    have h:=decrease m t tp a.sparse
    have pos:=Decoding.part_nonneg Finset.univ (fun x=>target a.p.c x-ModelProjection.read c.entries x)
    change 0≤Decoding.dist (target a.p.c) (ModelProjection.read c.entries) at pos
    have last:=u.near
    change 2*Decoding.dist (target a.p.c) (ModelProjection.read c.entries)≤Decoding.dist (target a.p.c) (ModelProjection.read u.xs) at h
    omega,TrimRows.length c,by
      have h:c.kept.Nodup:=(List.take_sublist _ _).nodup (unique_order m t)
      change ((c.kept.map (fun x=>(x,c.val x))).map Prod.fst).Nodup
      rw [List.map_map];change (c.kept.map id).Nodup;rw [List.map_id];exact h⟩
def iter (a:Problem) (t:ℕ) (tp:0<t):ℕ→Approx a.p
  | 0=>zero a.p
  | j+1=>advance a t tp (iter a t tp j)
def rounds (p:Origin):=p.v+p.v+1
theorem geometric (a:Problem) (t:ℕ) (tp:0<t) (j:ℕ):
    (2:ℤ)^j*Decoding.dist (target a.p.c) (ModelProjection.read (iter a t tp j).xs)≤M a.p := by
  induction j with
  | zero=>rw [pow_zero,one_mul];exact (zero a.p).near
  | succ j ih=>
    have h:=decrease ((iter a t tp j).model a.positive) t tp a.sparse
    change 2*Decoding.dist (target a.p.c) (ModelProjection.read (iter a t tp (j+1)).xs)≤
      Decoding.dist (target a.p.c) (ModelProjection.read (iter a t tp j).xs) at h
    rw [pow_succ,mul_assoc];exact (mul_le_mul_of_nonneg_left h (by positivity)).trans ih
theorem exact_ (a:Problem) (t:ℕ) (tp:0<t):ModelProjection.read (iter a t tp (rounds a.p)).xs=target a.p.c := by
  apply Decoder.dist_zero;by_contra h
  let d:=Decoding.dist (target a.p.c) (ModelProjection.read (iter a t tp (rounds a.p)).xs)
  have one:1≤d:=by dsimp only [d];omega
  have pos:0<M a.p:=by unfold M;positivity
  have high:=mul_le_mul_of_nonneg_left one (by positivity : 0≤M a.p*2)
  rw [mul_one] at high
  have low:=geometric a t tp (rounds a.p)
  change (2:ℤ)^(a.p.v+a.p.v+1)*d≤M a.p at low
  rw [pow_succ] at low;change M a.p*2*d≤M a.p at low;omega
end Paper7.NormalBarrier.SparseWalshCI.PhysicalRounds
#print axioms Paper7.NormalBarrier.SparseWalshCI.PhysicalRounds.decrease
#print axioms Paper7.NormalBarrier.SparseWalshCI.PhysicalRounds.exact_

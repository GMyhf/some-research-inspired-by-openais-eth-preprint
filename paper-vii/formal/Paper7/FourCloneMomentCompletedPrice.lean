import Paper7.FourCloneMomentJointOriginal
import Paper7.FourCloneMomentInterpolationWork

/-! Sum the costs over the actually populated pin orders. Each returned
sample has its own space in the physical interpolation file. The joint
marginal algorithm computes one linear readout for each such list. -/
noncomputable section
namespace Paper7.FourCloneMoment.OriginalFile
open CNF Label PaperRing FinitePrecision NativeNetwork NativePackets ModeLabels Locations Joint MarkedRows
open scoped Classical BigOperators Polynomial
variable {V K:Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (G:Finset (V×V)) (key:V→K) (reg:∀v,GraphCutMoments.degree G v=3)
variable {N E X:ℕ} (vi:V≃Fin N) (ei:G≃Fin E) (ex:K≃Fin X)
variable (σ:V→Bool) (big:4≤PermissionSchedule.appendixDepth (inputSize G)) (pairs:twoPins key)
abbrev orderOps (t:Us_ G key reg vi ei ex) (b:Seats_ G key reg vi ei ex σ t):=
  (actualRead G key reg vi ei ex σ t b.val).ops+(computedGain G key reg vi ei ex t b.val).ops+3
def jointOps:ℕ:=∑t,∑b,orderOps G key reg vi ei ex σ t b
def ticketCap (m:ℕ):=ticketOps m m (3*m) 64 m m
theorem ticket_mono (m l d a b:ℕ) (hl:l≤m) (hd:d≤3*m) (ha:a≤m) (hb:b≤m):ticketOps m l d 64 a b≤ticketCap m:=by
  dsimp only [ticketCap,ticketOps,marginalOps,packOps,rowOps,colOps]
  gcongr
include big pairs in
theorem per_order (t:Us_ G key reg vi ei ex) (b:Seats_ G key reg vi ei ex σ t):
    orderOps G key reg vi ei ex σ t b≤2*ticketCap (M G)+3:=by
  let ρ:=fun _:V=>false;let m:=M G;let L':=L G;let B':=B G key reg vi ei ex;let s:=tag_ G key reg vi ei ex
  let F:=rationalBoard G key reg vi ei ex σ;let O:=rationalChart G key reg vi ei ex σ
  let F0:=rationalBoard G key reg vi ei ex ρ;let O0:=rationalChart G key reg vi ei ex ρ
  have a:k G+1≤m:=(Nat.lt_two_pow_self (n:=k G+1)).le.trans (numbers_fee G reg big).1
  have Lmax:L'≤m:=(numbers_fee G reg big).1
  have Bmax:B'≤3*m:=(Nat.le_mul_of_pos_right B' (Nat.two_pow_pos _)).trans (paper_geometry G key reg vi ei ex σ big pairs).2.2
  have bmax:b.val≤m:=(Nat.le_succ _).trans ((pin_location G key reg vi ei ex σ t b).2.2.trans Lmax)
  have compare:ticketOps m L' B' 64 (k G+1) b.val≤ticketCap m:=ticket_mono m L' B' _ _ Lmax Bmax a bmax
  have out:= (Joint.charged G reg σ F O s (Nat.zero_lt_succ _) (precision G) t.1 t.2.2 b.val).trans compare
  have pub:= (gain_charge G reg ρ F0 O0 s (Nat.zero_lt_succ _) (precision G) t.1 t.2.2 b.val).trans compare
  apply Nat.add_le_add_right
  exact (Nat.add_le_add out pub).trans_eq (by ring)
include big pairs in
theorem all_orders:jointOps G key reg vi ei ex σ≤Fintype.card V*(2*ticketCap (M G)+3):=by
  let F:=form G key reg vi ei ex σ;let O:=chart_ G key reg vi ei ex σ
  let cap:=2*ticketCap (M G)+3
  have each (t:Us_ G key reg vi ei ex):∑b,orderOps G key reg vi ei ex σ t b≤(positions G reg σ F O t).card*cap:=by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun b _=>per_order G key reg vi ei ex σ big pairs t b)
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun t _=>each t)
  rw [←Finset.sum_mul] at h
  have count_:(∑t,(positions G reg σ F O t).card)=Fintype.card V:=Nat.add_right_cancel (Locations.count G reg σ F O)
  exact h.trans_eq (congrArg (·*cap) count_)
end Paper7.FourCloneMoment.OriginalFile
#print axioms Paper7.FourCloneMoment.OriginalFile.all_orders

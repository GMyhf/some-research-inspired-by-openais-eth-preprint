import Paper7.FourCloneMomentPaperReads

/-! Account for all 64 baseline children, every actual singleton and
all graph-only backgrounds, signed elimination rows and the kernel
table. Costs are accumulated over the physical pin sets, so a heavily
populated tile pays for all of its required moment orders. -/
noncomputable section
namespace Paper7.FourCloneMoment.OriginalFile
open CNF Label PaperRing FinitePrecision NativeNetwork NativePackets ModeLabels Locations
open SeparatorList PermissionSchedule NativePhysicalSlots.Packing
open scoped Classical BigOperators
variable {V K:Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (G:Finset (V×V)) (key:V→K) (regular:∀v,GraphCutMoments.degree G v=3)
variable {N E X:ℕ} (vertex:V≃Fin N) (edge:G≃Fin E) (external:K≃Fin X)
variable (σ:V→Bool) (large:4≤appendixDepth (inputSize G))
abbrev M:=Fintype.card (Wire G)
abbrev L:=2^(k G+1)
include regular in
theorem numbers_fee (large:4≤appendixDepth (inputSize G)):
    L G≤M G ∧ precision G≤41*(M G)^2:=by
  let s:=inputSize G;let m:=M G;let u:=appendixDepth s;let p:=precision G
  have sched:=schedule G regular large;dsimp only at sched
  have l:2^(2*u)≤m:=by
    have grid:0<classes (2*u):=by dsimp [classes,W];positivity
    have cut:2^(2*u)≤16*2^(2*u)*classes (2*u):=(Nat.le_mul_of_pos_left _ (by decide:0<16)).trans (Nat.le_mul_of_pos_right _ grid)
    exact cut.trans sched.2.1
  have us:u≤m:=(Nat.lt_two_pow_self (n:=u)).le.trans ((Nat.pow_le_pow_right (by decide) (show u≤2*u by omega)).trans l)
  have raw:=original_numbers G regular;have siz:1 < inputSize G:=by
    by_contra! low;have h:=Nat.clog_mono_right 2 low;rw [Nat.clog_one_right] at h
    change 4≤Nat.clog 2 (inputSize G)/131072 at large;omega
  have po:initialPrecision V≤1*m:=by dsimp only [m,M];omega
  have up:=((NativeMersenne.Budget.precision m u (initialPrecision V) 1 large us po).2)
  have side:NativeMersenne.Budget.side u=2^(2*u):=rfl
  rw [side] at up
  refine ⟨(congrArg (2^·) (depth G large)).trans_le l,?_⟩
  have uok:0<u:=by exact Nat.lt_of_lt_of_le (by decide:0<4) large
  exact (Nat.le_mul_of_pos_right p uok).trans (up.trans ((Nat.mul_le_mul_left _ l).trans_eq (by ring)))
def token (t:Us G key regular vertex edge external) (b:Fin (pinSet G key regular vertex edge external σ t).card):ℕ:=
  let q:=precision G;let s:=tag_ G key regular vertex edge external;let ρ:=fun _:V=>false
  let F:=form G key regular vertex edge external σ;let O:=chart_ G key regular vertex edge external σ
  let F0:=form G key regular vertex edge external ρ;let O0:=chart_ G key regular vertex edge external ρ
  (momentCode G regular σ F O q s t.1 t.2.2 b.val).ops+(momentCode G regular ρ F0 O0 q s t.1 t.2.2 b.val).ops+
    (operations (keys (numbers G regular σ F O t) b)+7*(positions G regular σ F O t).card+3)
def tokenMax (m:ℕ):ℕ:=2*(1+m*(122886+m+m*114690))+15*(m+1)^2
omit [Fintype K] in
theorem token_bound (t:Us G key regular vertex edge external) (b:Fin (pinSet G key regular vertex edge external σ t).card)
    (Llim:L G≤M G):token G key regular vertex edge external σ t b≤tokenMax (M G):=by
  let R:=field G;let ρ:=fun _:V=>false;let m:=M G;let l:=L G
  let F:=form G key regular vertex edge external σ;let O:=chart_ G key regular vertex edge external σ;let s:=tag_ G key regular vertex edge external
  let F0:=form G key regular vertex edge external ρ;let O0:=chart_ G key regular vertex edge external ρ
  let d:=(positions G regular σ F O t).card
  have range:d≤m:=(positions_bound G regular σ F O (Nat.zero_lt_succ _) t).trans Llim
  have small:b.val≤m:=b.isLt.le.trans range
  have fees:=moment_ops G regular σ F O (precision G) s (Nat.zero_lt_succ _) t.1 t.2.2 b.val
  have back:=moment_ops G regular ρ F0 O0 (precision G) s (Nat.zero_lt_succ _) t.1 t.2.2 b.val
  have row:=row_price (numbers G regular σ F O t) b
  have lops:l*(122886+b.val+m*114690)≤m*(122886+m+m*114690):=Nat.mul_le_mul Llim (by omega)
  have sq:=Nat.pow_le_pow_left (Nat.add_le_add_right range 1) 2
  unfold token tokenMax;change _+_+(operations _+7*d+3)≤_;dsimp only [m,l,M,L,d] at lops sq range
  nlinarith only [fees,back,row,lops,sq]
def allOps:ℕ:=
  (kernelTable (k G+1) (precision G)).additions+
  (∑g:Fin 64,(baseCode G regular σ (form G key regular vertex edge external σ) (chart_ G key regular vertex edge external σ) g (precision G)).ops)+
    ∑t,∑b,token G key regular vertex edge external σ t b
def callOps (m:ℕ):ℕ:=2*m^2+64*(1+m*114690)+m*tokenMax m
omit [Fintype K] in
include large in
theorem charged:allOps G key regular vertex edge external σ≤callOps (M G):=by
  let m:=M G;let F:=form G key regular vertex edge external σ;let O:=chart_ G key regular vertex edge external σ
  have limit:=(numbers_fee G regular large).1
  have kern:=(binomial_additions (k G+1) (precision G)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left limit 2))
  have bas:=Finset.sum_le_sum (s:=Finset.univ) (fun (g:Fin 64) _=>base_ops G regular σ F O g (precision G))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at bas
  have each (t:Us G key regular vertex edge external):∑b,token G key regular vertex edge external σ t b≤(positions G regular σ F O t).card*tokenMax m:=by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun b _=>token_bound G key regular vertex edge external σ t b limit)
  have all_:=Finset.sum_le_sum (s:=Finset.univ) (fun t _=>each t)
  rw [←Finset.sum_mul] at all_
  have cnt:=Locations.count G regular σ F O;have sum_:(∑t,(positions G regular σ F O t).card)=Fintype.card V:=by omega
  have totals:=original_numbers G regular
  have vm:Fintype.card V≤m:=by dsimp only [m,M];omega
  exact Nat.add_le_add (Nat.add_le_add kern bas) (all_.trans (Nat.mul_le_mul_right (tokenMax m) (sum_.trans_le vm)))
end Paper7.FourCloneMoment.OriginalFile
#print axioms Paper7.FourCloneMoment.OriginalFile.numbers_fee
#print axioms Paper7.FourCloneMoment.OriginalFile.charged

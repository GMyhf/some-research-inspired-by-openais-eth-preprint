import Paper7.FourCloneMomentCompletedPrice
import Paper7.FourCloneMomentPrefixWidth

/-! Bit-price the joint reads, graph arithmetic, and the physical
ordinary interpolation input for every populated order. The bound on
input movement includes the original extension degree and bit width. -/
noncomputable section
namespace Paper7.FourCloneMoment.OriginalFile
open CNF Label PaperRing FinitePrecision NativeNetwork NativePackets ModeLabels Locations Joint SeparatorList
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical BigOperators Polynomial
variable {V K:Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (G:Finset (V×V)) (key:V→K) (reg:∀v,GraphCutMoments.degree G v=3)
variable {N E X:ℕ} (vi:V≃Fin N) (ei:G≃Fin E) (ex:K≃Fin X)
variable (σ:V→Bool) (big:4≤PermissionSchedule.appendixDepth (inputSize G)) (pairs:twoPins key)
def completedBits:ℕ:=jointOps G key reg vi ei ex σ*wordCharge (widthCap (M G) (precision G) 64)
def pinSources (C e:ℕ):ℕ:=∑t,∑b,
  let L:=(TenMenu.sampleFile G (payload G key reg vi ei ex σ big t b)).1;L+C*(L+1)^e
def sourceCap (m C e:ℕ):=let L:=4096*(m+1)^3;L+C*(L+1)^e
include big pairs in
theorem joint_bits:completedBits G key reg vi ei ex σ≤Fintype.card V*(2*ticketCap (M G)+3)*wordCharge (widthCap (M G) (41*(M G)^2) 64):=by
  apply Nat.mul_le_mul (all_orders G key reg vi ei ex σ big pairs)
  unfold widthCap wordCharge
  gcongr;exact (numbers_fee G reg big).2
omit [Fintype K] in
include big in
theorem source_bits (C e:ℕ):pinSources G key reg vi ei ex σ big C e≤Fintype.card V*sourceCap (M G) C e:=by
  let F:=form G key reg vi ei ex σ;let O:=chart_ G key reg vi ei ex σ
  let one:=fun t (b:Seats_ G key reg vi ei ex σ t)=>(TenMenu.sampleFile G (payload G key reg vi ei ex σ big t b)).1
  have bound (t:Us_ G key reg vi ei ex) (b:Seats_ G key reg vi ei ex σ t):one t b+C*(one t b+1)^e≤sourceCap (M G) C e:=by
    have h:=TenMenu.poly_size G reg (payload G key reg vi ei ex σ big t b)
    unfold sourceCap;exact Nat.add_le_add h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _))
  have local_ (t:Us_ G key reg vi ei ex):∑b, (one t b+C*(one t b+1)^e)≤(positions G reg σ F O t).card*sourceCap (M G) C e:=by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun b _=>bound t b)
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun t _=>local_ t)
  rw [←Finset.sum_mul] at h
  have count:(∑t,(positions G reg σ F O t).card)=Fintype.card V:=Nat.add_right_cancel (Locations.count G reg σ F O)
  exact h.trans_eq (congrArg (·*sourceCap (M G) C e) count)
def decoderOps:ℕ:=
  let pub:=fun _:V=>false;let s:=tag_ G key reg vi ei ex
  let F:=form G key reg vi ei ex pub;let O:=chart_ G key reg vi ei ex pub;let p:=precision G
  (kernelTable (k G+1) p).additions+(∑g:Fin 64,(baseCode G reg pub F O g p).ops)+
    ∑t:Us_ G key reg vi ei ex,∑b:Seats_ G key reg vi ei ex pub t,
      ((momentCode G reg pub F O p s t.1 t.2.2 b.val).ops+
      (operations (keys (numbers G reg pub F O t) b)+7*(positions G reg pub F O t).card+3))
def decodeBits:ℕ:=decoderOps G key reg vi ei ex*wordCharge (rowWidth (precision G) (L G))
omit [Fintype K] in
include big in
theorem decoder_bound:decodeBits G key reg vi ei ex≤bitCap (M G):=by
  let pub:=fun _:V=>false
  apply le_trans _ (bit_work G key reg vi ei ex pub big)
  apply Nat.mul_le_mul_right _;unfold decoderOps allOps;dsimp only
  apply Nat.add_le_add_left;apply Finset.sum_le_sum;intro t _;apply Finset.sum_le_sum;intro b _
  exact Nat.add_le_add_right (Nat.le_add_left _ _) _
def entireWork (C e:ℕ):ℕ:=completedBits G key reg vi ei ex σ+pinSources G key reg vi ei ex σ big C e+decodeBits G key reg vi ei ex
def wholeCap (n m C e:ℕ):=n*(2*ticketCap m+3)*wordCharge (widthCap m (41*m^2) 64)+n*sourceCap m C e+bitCap m
include pairs in
theorem all_bits (C e:ℕ):entireWork G key reg vi ei ex σ big C e≤wholeCap (Fintype.card V) (M G) C e:=
  Nat.add_le_add (Nat.add_le_add (joint_bits G key reg vi ei ex σ big pairs) (source_bits G key reg vi ei ex σ big C e)) (decoder_bound G key reg vi ei ex big)
end Paper7.FourCloneMoment.OriginalFile
#print axioms Paper7.FourCloneMoment.OriginalFile.all_bits

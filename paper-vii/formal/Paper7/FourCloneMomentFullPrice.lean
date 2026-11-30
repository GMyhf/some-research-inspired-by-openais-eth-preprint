import Paper7.FourCloneMomentChildPrice
import Paper7.FourCloneMomentSeatPrice
import Paper7.FourCloneMomentScoreTrace

/-! Explicit polynomial bounds for the graph-only fixing trace and
physical packing scans, the full set of native source words, all
charged integer eliminations, and serialization in the original
extension. -/
noncomputable section
namespace Paper7.FourCloneMoment.Label
open CNF Conditional NativePhysicalSlots.Packing
open scoped Classical BigOperators
variable {V K:Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (G:Finset (V×V)) (key:V→K) (regular:∀v,GraphCutMoments.degree G v=3) {n q k M:ℕ}
variable (id:Fin M≃Wire G) (ids:Key G K≃Fin n) (letters:Tape k≃Fin q) (pos:0<q)
def traceCost:ℕ:=(fixes pos (layoutTerms G key regular ids letters) (fun _=>none) (List.finRange n)).2
def traceCap (m:ℕ):ℕ:=searchCharge (4*m) (64^4*m) 12 (2*m^2)
theorem public_time (onto:Function.Surjective key)
    (scale:129024*(classes (k+1))^2≤Fintype.card (Wire G)):
    traceCost G key regular ids letters pos≤traceCap (Fintype.card (Wire G)):=by
  let m:=Fintype.card (Wire G);let T:=layoutTerms G key regular ids letters
  have step:=final_price pos T (fun _=>none) (List.finRange n)
  rw [List.length_finRange] at step
  have blocks:=key_budget G key regular ids onto
  have alphabet:=letters_budget G letters scale
  have subset:Fintype.card (V×Fin 4)≤m:=by change _≤Fintype.card (Wire G);rw [CNF.wire_count G regular,CNF.matching_size];omega
  have terms:T.length≤2*m^2:=by rw [size_terms];have h:=Nat.pow_le_pow_left subset 2;change m^2+_≤_;omega
  apply step.trans;unfold traceCap searchCharge scoreCost;gcongr
def placeTime (tag:Fin M→Class (k+1)) (marked:Fin M→Bool):ℕ:=
  Seats.loadWork tag+∑e,(Seats.rankScan tag marked e).2
theorem seats_time (tag:Fin M→Class (k+1)) (marked:Fin M→Bool) (room:classes (k+1)≤M):
    placeTime tag marked≤M*(M+2)+M*(3*M+3):=by
  rw [placeTime,Seats.peak_price];exact Nat.add_le_add (Nat.mul_le_mul_right _ room) (Seats.all_ranks tag marked)
end Paper7.FourCloneMoment.Label
noncomputable section
namespace Paper7.FourCloneMoment.OriginalFile
open CNF Label SeparatorList NativeDfsLeaf.RingFiles Locations PermissionSchedule
open scoped Classical BigOperators
variable {V K:Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (G:Finset (V×V)) (key:V→K) (regular:∀v,GraphCutMoments.degree G v=3)
variable {N E X:ℕ} (vertex:V≃Fin N) (edge:G≃Fin E) (external:K≃Fin X)
variable (σ:V→Bool) (large:4≤appendixDepth (inputSize G))
def allBits:ℕ:=allOps G key regular vertex edge external σ*wordCharge (rowWidth (precision G) (L G))
def bitCap (m:ℕ):ℕ:=callOps m*wordCharge (rowWidth (41*m^2) m)
omit [Fintype K] in
include large in
theorem bit_work:allBits G key regular vertex edge external σ≤bitCap (M G):=by
  have lim:=numbers_fee G regular large
  apply Nat.mul_le_mul (charged G key regular vertex edge external σ large)
  unfold wordCharge rowWidth;gcongr <;>first |exact lim.1|exact lim.2
def serialized (large:4≤appendixDepth (inputSize G)):ℕ:=
  (∑g,(block (inputSize G) (precision G) 1 (baseObject G key regular vertex edge external σ g)).length)+
    ∑t,∑b,(block (inputSize G) (precision G) 1 (momentObject G key regular vertex edge external σ large t b)).length
omit [Fintype K] in
theorem full_bytes:
    serialized G key regular vertex edge external σ large=(N+64)*PermissionModulusSchedule.degree (inputSize G)*precision G:=by
  let m:=M G;let F:=form G key regular vertex edge external σ;let O:=chart_ G key regular vertex edge external σ
  have num:=Locations.count G regular σ F O
  have n_:Fintype.card V=N:=(Fintype.card_congr vertex).trans (Fintype.card_fin _)
  have sum_:(∑t:Us G key regular vertex edge external,(pinSet G key regular vertex edge external σ t).card)=N:=
    (Nat.add_right_cancel num).trans n_
  unfold serialized
  simp only [width,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←Finset.sum_mul]
  let w:=PermissionModulusSchedule.degree (inputSize G)*precision G
  exact (congrArg (fun x:ℕ=>64*w+x*w) sum_).trans (by dsimp [w];ring)
end Paper7.FourCloneMoment.OriginalFile
#print axioms Paper7.FourCloneMoment.Label.public_time
#print axioms Paper7.FourCloneMoment.OriginalFile.bit_work
#print axioms Paper7.FourCloneMoment.OriginalFile.full_bytes

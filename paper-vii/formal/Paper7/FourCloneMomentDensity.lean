import Paper7.FourCloneMomentOccupancy
import Paper7.FourCloneMomentExpectation

/-! An explicit density threshold turns the joint energy certificate
into the two strictly real matching seats per packet copy. All
inequalities are stated in the exact public sizes of the graph. -/
noncomputable section
namespace Paper7.FourCloneMoment.Label
open CNF MainAverage NativePhysicalSlots NativePhysicalSlots.Packing SourceSeats
open scoped Classical BigOperators
variable {V K:Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (G:Finset (V×V)) (key:V→K) (regular:∀v,GraphCutMoments.degree G v=3) {M k:ℕ}
variable (id:Fin M≃Wire G) (x:Key G K→Tape k)
theorem radius (M D:ℕ) (d:0<D) (room:129024*D^2≤M):
    504*(M:ℚ)≤((M:ℚ)/D/16)^2:=by
  have s:129024*(D:ℚ)^2≤M:=by exact_mod_cast room
  have prod:=mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α:=ℚ) M)
  have hz:(0:ℚ)<D:=by exact_mod_cast d
  rw [div_pow,div_pow];apply (le_div_iff₀ (by positivity)).mpr
  apply (le_div_iff₀ (by positivity)).mpr;nlinarith only [prod]
omit [Fintype K] [DecidableEq K] in
theorem loads (budget:objective G key regular x≤504*(M:ℚ)) (room:129024*(classes (k+1))^2≤M)
    (c:Class (k+1)):
    16*(load (physicalTag G key regular id x) c)*(classes (k+1))≤17*M ∧
    5*M≤48*(Seats.firstCount (physicalTag G key regular id x) c (mark G id))*(classes (k+1)):=by
  let D:=classes (k+1);let q:ℚ:=(M:ℚ)/D
  have dp:0<D:=by dsimp [D,classes,W];positivity
  have dp':(0:ℚ)<D:=by exact_mod_cast dp
  have total:Fintype.card (Wire G)=M:=(Fintype.card_congr id).symm.trans (Fintype.card_fin M)
  have six:6*Fintype.card (V×Fin 4)=M:=by rw [matching_size,←total,CNF.wire_count G regular];ring
  have six':(Fintype.card (V×Fin 4):ℚ)=(M:ℚ)/6:=by
    have h:(6:ℚ)*(Fintype.card (V×Fin 4):ℚ)=M:=by exact_mod_cast six
    linarith
  have size_:Fintype.card (Class (k+1))=D:=(Fintype.card_congr (number (k+1))).trans (Fintype.card_fin _)
  have eb:=energy_term (wire G key regular x) c
  have mb:=energy_term (fun u:V×Fin 4=>wire G key regular x (selected G u)) c
  rw [exact_load G key regular id x,total,size_] at eb
  rw [exact_prefix G key regular id x,six',size_] at mb
  have v:0≤energy (wire G key regular x):=energy_nonneg _
  have m:0≤energy (fun u:V×Fin 4=>wire G key regular x (selected G u)):=energy_nonneg _
  unfold objective at budget
  have full:((load (physicalTag G key regular id x) c:ℚ)-q)^2≤(q/16)^2:=
    eb.trans ((by linarith:energy (wire G key regular x)≤504*(M:ℚ)).trans (radius M D dp room))
  have marked_:((Seats.firstCount (physicalTag G key regular id x) c (mark G id):ℚ)-(M:ℚ)/6/D)^2≤(q/16)^2:=
    mb.trans ((by linarith:energy (fun u:V×Fin 4=>wire G key regular x (selected G u))≤504*(M:ℚ)).trans (radius M D dp room))
  have pos:0≤q/16:=by dsimp [q];positivity
  have up:=(abs_le_of_sq_le_sq' full pos).2
  have low:=(abs_le_of_sq_le_sq' marked_ pos).1
  dsimp [q] at up low;field_simp at up low
  have hi:(16:ℚ)*(load (physicalTag G key regular id x) c:ℚ)*D≤17*M:=by linarith only [up]
  have lo:(5:ℚ)*M≤48*(Seats.firstCount (physicalTag G key regular id x) c (mark G id):ℚ)*D:=by linarith only [low]
  exact ⟨by exact_mod_cast hi,by exact_mod_cast lo⟩
omit [Fintype K] [DecidableEq K] in
theorem enough (budget:objective G key regular x≤504*(M:ℚ)) (room:129024*(classes (k+1))^2≤M)
    (side:16*2^(k+1)*classes (k+1)≤M) (large:64≤2^(k+1)):
    (∀c,2*copies (physicalTag G key regular id x)≤Seats.firstCount (physicalTag G key regular id x) c (mark G id)) ∧
    packets (physicalTag G key regular id x)*2^(k+1)≤3*M:=by
  let tag:=physicalTag G key regular id x;let D:=classes (k+1);let L:=2^(k+1)
  have dp:0<D:=by dsimp [D,classes,W];positivity
  have h16:0<16*D:=by omega
  have peak_:peak tag*(16*D)≤17*M:=by
    apply (Nat.le_div_iff_mul_le h16).mp;apply Finset.sup_le;intro j _
    apply (Nat.le_div_iff_mul_le h16).mpr
    simpa only [D,tag,classes,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using (loads G key regular id x budget room ((number _).symm j)).1
  have pad:copies tag*L≤peak tag+L:=(pad_lt tag).le
  have padded:copies tag*L*(16*D)≤18*M:=by
    have bound:=Nat.mul_le_mul_right (16*D) pad
    have small:L*(16*D)≤M:=by simpa only [L,D,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using side
    rw [Nat.add_mul] at bound;omega
  constructor
  · intro c
    have marks:= (loads G key regular id x budget room c).2
    have width:64*(copies tag*D)≤copies tag*L*D:=by
      calc _=(copies tag*64)*D:=by ring
           _≤_:=Nat.mul_le_mul_right D (Nat.mul_le_mul_left _ large)
    have f:16*(copies tag*L*D)≤18*M:=by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using padded
    have g:5*M≤48*(Seats.firstCount tag c (mark G id)*D):=by simpa only [Nat.mul_assoc] using marks
    have h:2*copies tag*D≤Seats.firstCount tag c (mark G id)*D:=by rw [Nat.mul_assoc];omega
    exact Nat.le_of_mul_le_mul_right h dp
  · change D*copies tag*L≤3*M
    have e:16*(D*copies tag*L)≤18*M:=by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using padded
    omega
end Paper7.FourCloneMoment.Label
#print axioms Paper7.FourCloneMoment.Label.enough

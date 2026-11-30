import Paper7.FourCloneMomentPublicDraw
import Paper7.FourCloneMomentPaperSize

/-! Number of trial candidates, integer summands and possible seed
assignments in the implemented graph-only conditional search. A
single candidate score enumerates at most q^12 possibilities per
term, and its nonnegative accumulator has the displayed worst-case
value. The exterior alphabet is the actual matching's public edge
list. -/
noncomputable section
namespace Paper7.FourCloneMoment.Label
open CNF LocalLaw Conditional CollisionTerms
open scoped Classical BigOperators
variable {V K:Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (G:Finset (V×V)) (key:V→K) (regular:∀v,GraphCutMoments.degree G v=3) {n q k:ℕ}
variable (ids:Key G K≃Fin n) (letters:Tape k≃Fin q)
def visits (n q terms:ℕ):ℕ:=n*q*2*terms*q^12
def cap (q terms:ℕ):ℕ:=q^12*terms
omit [DecidableEq K] in
include regular ids in
theorem key_budget (onto:Function.Surjective key):n≤4*Fintype.card (Wire G):=by
  have raw:=original_numbers G regular
  have keys: Fintype.card K≤Fintype.card V:=Fintype.card_le_of_surjective key onto
  have eq_:Fintype.card (Key G K)=n:=(Fintype.card_congr ids).trans (Fintype.card_fin _)
  have k_:Fintype.card (Key G K)=Fintype.card (Site G)+Fintype.card (V⊕K):=Fintype.card_sum
  have s_:Fintype.card (Site G)=Fintype.card (Literal G)+inputSize G:=Fintype.card_sum
  have d_:Fintype.card (V⊕K)=Fintype.card V+Fintype.card K:=Fintype.card_sum
  have lit:Fintype.card (Literal G)=12*Fintype.card V:=MainClonedCNF.port_card G regular
  omega
omit [DecidableEq V] in
include letters in
theorem letters_budget (dense:129024*(NativePhysicalSlots.Packing.classes (k+1))^2≤Fintype.card (Wire G)):
    q≤64^4*Fintype.card (Wire G):=by
  have card:Fintype.card (Tape k)=q:=(Fintype.card_congr letters).trans (Fintype.card_fin _)
  simp only [Tape,Head,Dice.Offset,Paper7.FourCloneMoment.Symbols.S,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at card
  have step:64^k≤64^(k+1):=Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
  let D:=NativePhysicalSlots.Packing.classes (k+1)
  have room:64^(k+1)≤D:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide:0<64))
  have Dpos:0<D:=by dsimp [D,NativePhysicalSlots.Packing.classes,NativePhysicalSlots.Packing.W];positivity
  have DD:D≤D^2:=by rw [pow_two];exact Nat.le_mul_of_pos_right _ Dpos
  have M:D^2≤Fintype.card (Wire G):=by change 129024*D^2≤_ at dense;omega
  have k_:64^k≤Fintype.card (Wire G):=step.trans (room.trans (DD.trans M))
  rw [←card];change 64^k*(64*(63*(64*63)))≤_
  calc _≤64^k*64^4:=Nat.mul_le_mul_left _ (by decide)
       _≤_:=by rw [Nat.mul_comm];exact Nat.mul_le_mul_left _ k_
theorem scan_budget (onto:Function.Surjective key) (dense:129024*(NativePhysicalSlots.Packing.classes (k+1))^2≤Fintype.card (Wire G)):
    let M:=Fintype.card (Wire G);let T:=layoutTerms G key regular ids letters
    visits n q T.length≤16*(64^4)^13*M^16 ∧ cap q T.length≤2*(64^4)^12*M^14:=by
  let M:=Fintype.card (Wire G);let D:=64^4;let T:=layoutTerms G key regular ids letters
  have N:n≤4*M:=key_budget G key regular ids onto
  have Q:q≤D*M:=letters_budget G letters dense
  have subset:Fintype.card (V×Fin 4)≤M:=by change _≤Fintype.card (Wire G);rw [CNF.wire_count G regular,CNF.matching_size];omega
  have terms:T.length≤2*M^2:=by
    rw [size_terms];have h:=Nat.pow_le_pow_left subset 2;change M^2+_≤_;omega
  have pow:=Nat.pow_le_pow_left Q 12
  constructor
  · change n*q*2*T.length*q^12≤_;apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 2 (Nat.mul_le_mul N Q)) terms) pow).trans
    change _≤16*D^13*M^16;ring_nf;exact le_rfl
  · change q^12*T.length≤_;apply (Nat.mul_le_mul pow terms).trans
    change _≤2*D^12*M^14;ring_nf;exact le_rfl
end Paper7.FourCloneMoment.Label
#print axioms Paper7.FourCloneMoment.Label.scan_budget

import Paper7.AlgebraWordReduction
import Paper7.FinitePrecisionSelectedRecurrence
import Paper7.FiniteThreshold

/-! Exact threshold-path identities for the genuine frozen coordinates.
Every signed summand is multiplied in the original word algebra before
choosing a single ordinary nonnegative threshold representative. -/

namespace Paper7.NativeCount

open TruncatedProbeMenu NativeWords Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {A I:Type} [CommRing A] [Algebra Base A] [Fintype I] (b:Module.Basis I Base A)

noncomputable def coord (p:ℕ) (i:I) (w:NativeWords.Word A p) : FinitePrecision.Word p :=
  TruncatedProbeMenu.reduce p (b.repr (NativeWords.sectionOf p w) i)

theorem coord_reduce (p:ℕ) (i:I) (x:A) :
    coord b p i (NativeWords.reduce A p x)=TruncatedProbeMenu.reduce p (b.repr x i) :=
  (coordinates b _ _ p).mp (section_spec p (NativeWords.reduce A p x)) i

noncomputable def coordinate (p:ℕ) (i:I) : NativeWords.Word A p→+FinitePrecision.Word p where
  toFun:=coord b p i
  map_zero':=by rw [←map_zero (NativeWords.reduce A p),coord_reduce,map_zero,Finsupp.zero_apply,map_zero]
  map_add' x y:=by
    obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective y
    change coord b p i (NativeWords.reduce A p x+NativeWords.reduce A p y)=_
    rw [←map_add,coord_reduce,coord_reduce b p i x,coord_reduce b p i y,map_add,Finsupp.add_apply,map_add]

/-- One nonnegative accepting-path count suffices for any particular
coordinate of an arbitrary input sum in the actual native algebra. -/
theorem threshold_paths {W:Type} [Fintype W] (p:ℕ) (i:I) (f:W→NativeWords.Word A p) :
    coordinate b p i (∑w,f w)=
      (Nat.card {u:W × (Fin p→Bool) // FiniteThreshold.number u.2<(coordinate b p i (f u.1)).val}:FinitePrecision.Word p) := by
  classical
  let C (w:W) := {u:Fin p→Bool // FiniteThreshold.number u<(coordinate b p i (f w)).val}
  let E : {u:W×(Fin p→Bool) // FiniteThreshold.number u.2<(coordinate b p i (f u.1)).val} ≃ ((w:W)×C w) := {
    toFun := fun v=>⟨v.val.1,⟨v.val.2,v.property⟩⟩
    invFun := fun v=>⟨(v.1,v.2.val),v.2.property⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  rw [map_sum,Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum]
  apply sum_congr rfl;intro w _
  have h:=FiniteThreshold.threshold_count p (coordinate b p i (f w)).val (ZMod.val_lt _).le
  rw [Nat.card_eq_fintype_card] at h
  change _=((Fintype.card (C w):ℕ):FinitePrecision.Word p)
  rw [show Fintype.card (C w)=(coordinate b p i (f w)).val from h,ZMod.natCast_zmod_val]

/-- The reported creation-time integer with exactly p low digits. -/
theorem canonical_answer (p:ℕ) (i:I) (w:NativeWords.Word A p) :
    b.repr (NativeWords.least b p w) i=((coordinate b p i w).val:Base) :=
  least_coords b p w i

end Paper7.NativeCount

namespace Paper7.PacketCount

open FinitePrecision NativePackets NativeTiles ModeLabels SelectedRows SelectedPacket ModeChoices
  NativeCount TruncatedProbeMenu Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {a B d groups n p:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups) (small:d<a)
  (t:Word (a+1)) {A I:Type} [CommRing A] [Algebra Base A] [Fintype I] (b:Module.Basis I Base A)
  (z:NativeWords.Word A p) (β:Address s d n)

abbrev Picks (q:Fin B) (g:Fin groups) := Fin (L.rows q g)→Option (Target s q g d n)

noncomputable def weight (q:Fin B) (g:Fin groups) (x:PBits L q g) (pick:Picks (n:=n) L s q g) :
    NativeWords.Word A p :=
  if degreeOf pick=β q g then
    (∏i,action (if x.1 i then localVal L s t z q g i x.2 else 1-localVal L s t z q g i x.2)
      (fun v=>if x.1 i then targetCoeff L s small t z q g i v else -targetCoeff L s small t z q g i v)
      (pick i))*sourcePowers L s β q g x else 0

set_option maxHeartbeats 1600000 in
omit [Algebra Base A] in
theorem sum_picks (q:Fin B) (g:Fin groups) (x:PBits L q g) :
    entry L s small t z β q g x=∑pick:Picks L s q g,weight L s small t z β q g x pick := by
  classical
  rw [←computed_entry,computed,coefficient,sum_mul]
  apply sum_congr (by ext; simp);intro pick _
  by_cases h:degreeOf pick=β q g <;> simp [weight,h]

theorem packet_paths (q:Fin B) (g:Fin groups) (x:PBits L q g) (i:I) :
    coordinate b p i (entry L s small t z β q g x)=
    (Nat.card {u:Picks L s q g × (Fin p→Bool) //
      FiniteThreshold.number u.2<(coordinate b p i (weight L s small t z β q g x u.1)).val}:Word p) := by
  rw [sum_picks]
  exact threshold_paths b p i _

#print axioms packet_paths
#print axioms NativeCount.canonical_answer

end Paper7.PacketCount

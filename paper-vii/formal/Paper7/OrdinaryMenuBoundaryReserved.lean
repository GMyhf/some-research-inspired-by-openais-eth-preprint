import Paper7.OrdinaryMenuBoundaryRanks
import Paper7.OrdinaryMenuSeatNumbers

/-! Recognize the two designated physical row slots and their genuine
positive-clause half-wires in the original public ordinals. A filler
unit's variable half cannot be mistaken for its clause half. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary
open SourceSeats SourceHost SourceFilling
open scoped Classical
variable {a r b : ℕ}

def extremeSeat (z : Seat a r b) : Bool :=
  decide (z.1.2.2.val=0 ∧ (z.2.val=0 ∨ z.2.val+1=2^a))
theorem actual_extreme (ha : 0<a) (z : Seat a r b) :
    extremeSeat z=true ↔ ⟨z,rfl⟩∈Set.range (markPos ha (cell z)) := by
  rcases z with ⟨⟨q,j,t⟩,x⟩
  rw [extremeSeat,decide_eq_true_eq]
  change (t.val=0 ∧ (x.val=0 ∨ x.val+1=2^a)) ↔ _
  constructor
  · rintro ⟨qt,hx⟩
    have eq_ : t=0 := Fin.ext qt
    subst t
    rcases hx with left|right
    · have ex : x=extreme a false := Fin.ext left
      subst x
      exact ⟨(j,false),Subtype.ext (quarter_boundary q j false)⟩
    · have ex : x=extreme a true := Fin.ext (by change x.val=2^a-1;omega)
      subst x
      exact ⟨(j,true),Subtype.ext (quarter_boundary q j true)⟩
  · rintro ⟨⟨i,e⟩,match_⟩
    have pos := congrArg Subtype.val match_
    have quad := congrArg (fun s:Seat a r b=>s.1.2.2.val) pos
    have slot := congrArg (fun s:Seat a r b=>s.2.val) pos
    change 0=t.val at quad
    change (extreme a e).val=x.val at slot
    refine ⟨quad.symm,?_⟩
    cases e with
    | false => exact Or.inl slot.symm
    | true =>
      right
      change 2^a-1=x.val at slot
      have positive := Nat.two_pow_pos a
      omega

def markedNumber (b : ℕ) : Fin b×Bool≃Fin (2*b) :=
  ((Equiv.refl _).prodCongr finTwoEquiv.symm).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm b 2)))
theorem number_eq (v : Fin b×Bool) : (markedNumber b v).val=markCode v := by
  rcases v with ⟨x,e⟩
  cases e with
  | false=>change 0+2*x.val=2*x.val+0;omega
  | true=>change 1+2*x.val=2*x.val+1;omega

def seatMark (z : Seat a r b) : Fin b×Bool := (z.1.2.1,decide (z.2.val≠0))
theorem mark_index (ha : 0<a) (q : Cell a r) (v : Fin b×Bool) :
    seatMark (marked q v)=v := by
  obtain ⟨j,e⟩ := v
  cases e
  · rfl
  · change (j,decide (2^a-1≠0))=(j,true)
    have enough : 1<2^a := Nat.one_lt_two_pow ha.ne'
    exact congrArg (Prod.mk j) (decide_eq_true (by omega:2^a-1≠0))
theorem slot_of_mark (ha : 0<a) (z : Seat a r b) (yes : extremeSeat z=true) :
    marked (cell z) (seatMark z)=z := by
  obtain ⟨v,hv⟩ := (actual_extreme ha z).mp yes
  have s : marked (cell z) v=z := congrArg Subtype.val hv
  have id_ : seatMark z=v := by rw [←s,mark_index ha]
  rw [id_,s]

theorem seat_available (ha : 0<a) (q : Cell a r) (z : Fibre (cell (b:=b)) q) :
    z∉Set.range (markPos ha q) ↔ extremeSeat z.val=false := by
  obtain ⟨z,rfl⟩ := z
  rw [Bool.eq_false_iff]
  exact not_congr (actual_extreme ha z).symm

variable {U V : Type} [Fintype U] [Fintype V] (own : U×Bool→V)
  (l : V→Word a r) (c : U→Word a r)
def wireMark : OrdinaryMenu.E own l c b→Option ℕ
  | .inr (.inr ⟨_,_,i⟩,true) => if i.val<2*b then some i.val else none
  | _ => none
variable (ha : 0<a) (scarce : ∀u v,16*oldLoad own l c u v<height a b)
local notation "K" => OrdinaryMenuPublic.key (b:=b) own l c
theorem reads_mark (q : Cell a r) (v : Fin b×Bool) :
    wireMark own l c (markedWire own l c ha scarce q v).val=some (markCode v) := by
  change (if markCode v<2*b then some (markCode v) else none)=_
  rw [if_pos (code_lt v)]

theorem unique_mark (q : Cell a r) (z : Fibre K q) (v : Fin b×Bool) :
    wireMark own l c z.val=some (markCode v) ↔ z=markedWire own l c ha scarce q v := by
  constructor
  · intro hw
    rcases z with ⟨w,hq⟩
    rcases w with old|⟨odd|⟨C,R,i⟩,end_⟩
    · contradiction
    · cases end_ <;>contradiction
    · cases end_ with
      | false => contradiction
      | true =>
        change (R,C)=q at hq
        subst q
        change (if i.val<2*b then some i.val else none)=some (markCode v) at hw
        split at hw
        · have same : i.val=markCode v := Option.some.inj hw
          have id_ : i=⟨markCode v,(code_lt v).trans_le (budget own l c ha scarce (R,C))⟩:=Fin.ext same
          subst i
          rfl
        · contradiction
  · rintro rfl
    exact reads_mark own l c ha scarce q v

omit [Fintype V] in
theorem mark_bound (z : OrdinaryMenu.E own l c b) {n : ℕ}
    (seen : wireMark own l c z=some n) : n<2*b := by
  rcases z with old|⟨odd|⟨c,r,i⟩,end_⟩
  · contradiction
  · cases end_ <;>contradiction
  · cases end_ with
    | false => contradiction
    | true =>
      change (if i.val<2*b then some i.val else none)=some n at seen
      split at seen
      · obtain rfl := Option.some.inj seen
        assumption
      · contradiction

theorem wire_available (q : Cell a r) (z : Fibre K q) :
    z∉Set.range (markedWire own l c ha scarce q) ↔ wireMark own l c z.val=none := by
  constructor
  · intro absent
    cases hw : wireMark own l c z.val with
    | none => rfl
    | some i =>
      let ix : Fin (2*b) := ⟨i,mark_bound own l c z.val hw⟩
      let v := (markedNumber b).symm ix
      have num : markCode v=i := by rw [←number_eq];exact congrArg Fin.val ((markedNumber b).apply_symm_apply ix)
      rw [←num] at hw
      exact (absent ⟨v,((unique_mark own l c ha scarce q z v).mp hw).symm⟩).elim
  · intro hv ⟨v,h⟩
    rw [←h,reads_mark] at hv
    contradiction

namespace EntryFiles
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open SeatFiles
attribute [local irreducible] Prints Computes
theorem quarter : Num Entry.source (fun p=>p.z.1.2.2.val) := by
  apply (Capped.totalize (rem_ Entry.blockNum.computes (const Entry.source 4) (fun _=>by decide))).congr
  intro p
  apply congrArg tally
  change (p.z.1.2.2.val+4*p.z.1.2.1.val)%4=_
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.z.1.2.2.isLt]
theorem selected : Flag Entry.source (fun p=>extremeSeat p.z) := by
  let S:=Entry.source
  have q:=Capped.totalize (equals quarter.computes (const S 0))
  have first:=Capped.totalize (equals Entry.slot.computes (const S 0))
  have last:=Capped.totalize (equals Entry.slot.successor.computes Entry.fields_.2.2.2.computes)
  have edge:Flag S (fun p=>decide (p.z.2.val=0 ∨ p.z.2.val+1=p.L)):=by
    apply (NativeDfsLeaf.MaskFile.choose first (constant S [true]) last).congr
    intro p
    by_cases h:p.z.2.val=0 <;>simp [h]
  apply (ChoiceGrid.and_ q edge).congr
  intro p
  apply congrArg (fun v:Bool=>[v])
  exact (Bool.decide_and _ _).symm
end EntryFiles
end Paper7.OrdinaryMenuPublic.Boundary
#print axioms Paper7.OrdinaryMenuPublic.Boundary.actual_extreme
#print axioms Paper7.OrdinaryMenuPublic.Boundary.unique_mark
#print axioms Paper7.OrdinaryMenuPublic.Boundary.wire_available
#print axioms Paper7.OrdinaryMenuPublic.Boundary.EntryFiles.selected

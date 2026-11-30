import Paper7.OrdinaryMenuPublicBase
import Paper7.AlgebraSeatedClauses

/-! Number the original positive-only boundary packing. Designated
extreme slots have the public indices of their own positive clauses.
The two ordered complements are paired by their ordinals. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary
open SourceSeats SourceFilling SourceHost NativeNetwork
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
def remaining (s : I↪X) := {x:X//x∉Set.range s}
noncomputable instance (s : I↪X) : Fintype (remaining s) := by
  change Fintype {x:X//x∉Set.range s}
  infer_instance
def partition (s : I↪X) : I⊕remaining s≃X :=
  ((Equiv.ofInjective s s.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (·∈Set.range s))
omit [Fintype X] in
@[simp] theorem reserved (s : I↪X) (i : I) : partition s (.inl i)=s i := rfl
omit [Fintype X] in
@[simp] theorem unreserved (s : I↪X) (i : remaining s) : partition s (.inr i)=i.val := rfl
def rest (x : Order X) (y : Order Y) (s : I↪X) (w : I↪Y) (size : Fintype.card X=Fintype.card Y) :
    remaining s ≃ remaining w :=
  Order.equal (x.restrict (·∉Set.range s)) (y.restrict (·∉Set.range w)) (by
    have one := Fintype.card_congr (partition s)
    have two := Fintype.card_congr (partition w)
    simp only [Fintype.card_sum] at one two
    omega)
def extend (x : Order X) (y : Order Y) (s : I↪X) (w : I↪Y) (size : Fintype.card X=Fintype.card Y) : X≃Y :=
  (partition s).symm.trans (((Equiv.refl I).sumCongr (rest x y s w size)).trans (partition w))
theorem assigned (x : Order X) (y : Order Y) (s : I↪X) (w : I↪Y) (size : Fintype.card X=Fintype.card Y) (i : I) :
    extend x y s w size (s i)=w i := by
  have at_ : (partition s).symm (s i)=Sum.inl i := (partition s).symm_apply_eq.mpr rfl
  exact congrArg (fun q:I⊕remaining s=>partition w (Sum.map id (rest x y s w size) q)) at_
theorem fill_rest (x : Order X) (y : Order Y) (s : I↪X) (w : I↪Y) (size : Fintype.card X=Fintype.card Y)
    (i : remaining s) : extend x y s w size i.val=(rest x y s w size i).val := by
  have at_ : (partition s).symm i.val=Sum.inr i := (partition s).symm_apply_eq.mpr rfl
  exact congrArg (fun q:I⊕remaining s=>partition w (Sum.map id (rest x y s w size) q)) at_

variable {a r b : ℕ} {U V R : Type} [Fintype U] [Fintype V] [CommRing R]
  (own : U×Bool→V) (l : V→Word a r) (c : U→Word a r)
  (names : Order U) (ha : 0<a) (small : ∀x y,16*oldLoad own l c x y<height a b)
local notation "H" => height a b
local notation "K" => OrdinaryMenuPublic.key (b:=b) own l c
def markedWire (q : Cell a r) : (Fin b×Bool)↪Fibre K q where
  toFun k := ⟨.inr (.inr ⟨q.2,q.1,⟨markCode k,(code_lt k).trans_le (budget own l c ha small q)⟩⟩,true),rfl⟩
  inj' := by
    intro x y h
    apply code_injective
    let T : OrdinaryMenu.Tensors own ℤ := fun _ _=>0
    let ix := fun k:Fin b×Bool=>(⟨markCode k,(code_lt k).trans_le (budget own l c ha small q)⟩:
      Fin (halfFill H (oldLoad own l c q.1 q.2)))
    have eq_ : clauseWire own l c H T q.1 q.2 (ix x)=clauseWire own l c H T q.1 q.2 (ix y) :=
      Subtype.ext (congrArg (fun z:Fibre K q=>z.val) h)
    exact congrArg Fin.val (clause_injective own l c H T q.1 q.2 eq_)

include small in
omit [Fintype V] in
theorem capacity (u v : Word a r) : adjust (oldLoad own l c u v)≤H := by
  have := small u v;unfold adjust;split <;> omega
def within (q : Cell a r) : Fibre (cell (b:=b)) q≃Fibre K q :=
  extend (classSize q) ((wires own l c names).restrict (fun z=>K z=q))
    (markPos ha q) (markedWire own l c ha small q)
    ((class_size q).trans (fiber own l c (capacity own l c small) q).symm)
def placement : Seat a r b≃OrdinaryMenu.E own l c b := assemble K (within own l c names ha small)
theorem labels (z : Seat a r b) : K (placement own l c names ha small z)=cell z := assemble_cell ..
theorem prescribed (q : Cell a r) (i : Fin b×Bool) :
    placement own l c names ha small (marked q i)=(markedWire own l c ha small q i).val := by
  let f := within own l c names ha small
  have source (q' : Cell a r) (x : Fibre (cell (b:=b)) q') (h : q'=q) (loc : x.val=marked q i) :
      (f q' x).val=(markedWire own l c ha small q i).val := by
    subst q'
    have e : x=markPos ha q i := Subtype.ext loc
    rw [e]
    exact congrArg Subtype.val (assigned _ _ _ _ _ i)
  exact source _ _ (marked_cell q i) rfl

theorem positive (T : OrdinaryMenu.Tensors own R) (q : Cell a r) (j : Fin b) (s : Bool) :
    Positive (host own l c T b) (placement own l c names ha small ((q,(j,0)),extreme a s)) := by
  let z : Seat a r b := ((q,(j,0)),extreme a s)
  let Q := cell z
  have here := prescribed own l c names ha small Q (j,s)
  rw [show marked Q (j,s)=z from quarter_boundary ..] at here
  change Positive (host own l c T b) (placement own l c names ha small z)
  rw [here]
  intro x;rfl

end Paper7.OrdinaryMenuPublic.Boundary
#print axioms Paper7.OrdinaryMenuPublic.Boundary.assigned
#print axioms Paper7.OrdinaryMenuPublic.Boundary.labels
#print axioms Paper7.OrdinaryMenuPublic.Boundary.positive

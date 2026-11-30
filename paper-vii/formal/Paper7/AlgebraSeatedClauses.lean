import Paper7.AlgebraSeatedNetwork

/-! Classwise finite matching fills every real wire and puts an actual
fresh positive-unit clause at both extreme numerical slots of each
selected packet, simultaneously on the same padded original graph. -/

namespace Paper7.SourceSeats

open NativeNetwork SourceFilling SourceHost
attribute [local instance] Classical.propDecidable

variable {a r b:ℕ} {E R V U:Type} [Fintype E] [Fintype V] [Fintype U] [CommRing R]

noncomputable def realization (f:E→Cell a r) (card:∀c,Fintype.card (Fibre f c)=b*4*2^a)
    (I:Cell a r→Type) (pos:(c:Cell a r)→I c↪Fibre (cell (b:=b)) c)
    (w:(c:Cell a r)→I c↪Fibre f c) : Seat a r b ≃ E :=
  assemble f (fun c=>complete (Fintype.equivOfCardEq ((class_size c).trans (card c).symm)) (pos c) (w c))

theorem realization_cell (f:E→Cell a r) (card:∀c,Fintype.card (Fibre f c)=b*4*2^a)
    (I:Cell a r→Type) (pos:(c:Cell a r)→I c↪Fibre (cell (b:=b)) c)
    (w:(c:Cell a r)→I c↪Fibre f c) (z:Seat a r b) :
    f (realization f card I pos w z)=cell z := assemble_cell _ _ _

theorem realization_seat (f:E→Cell a r) (card:∀c,Fintype.card (Fibre f c)=b*4*2^a)
    (I:Cell a r→Type) (pos:(c:Cell a r)→I c↪Fibre (cell (b:=b)) c)
    (w:(c:Cell a r)→I c↪Fibre f c) (c:Cell a r) (i:I c) :
    realization f card I pos w (pos c i).val=(w c i).val := by
  let e:=fun c=>complete (Fintype.equivOfCardEq ((class_size c).trans (card c).symm)) (pos c) (w c)
  change (e (cell (pos c i).val) ⟨(pos c i).val,rfl⟩).val=_
  have gen (c':Cell a r) (x:Fibre (cell (b:=b)) c') (h:c'=c) (v:x.val=(pos c i).val) : (e c' x).val=(w c i).val := by
    subst c';have h':x=pos c i:=Subtype.ext v;rw [h'];exact congrArg Subtype.val (prescribed _ _ _ i)
  exact gen _ _ (pos c i).property rfl

def Positive (N:Net R) (e:N.E) : Prop := ∀x,N.lval (N.left e) x=if x e then 1 else 0

variable (own:U×Bool→V) (l:V→Word a r) (c:U→Word a r)
variable (T:(v:V)→({e:U×Bool // own e=v}→Bool)→R)

abbrev height (a b:ℕ) := b*4*2^a
noncomputable abbrev host (b:ℕ) := combined own l c (height a b) T
noncomputable def wireCell (b:ℕ) (v:(host own l c T b).E) : Cell a r :=
  (rowWord own l c (height a b) ((host own l c T b).left v),colWord own l c (height a b) ((host own l c T b).right v))

variable (ha:0<a) (small:∀u v,16*oldLoad own l c u v<height a b)

theorem four_height : 4∣height a b := ⟨b*2^a,by ring⟩

include small in
theorem wire_count (q:Cell a r) : Fintype.card (Fibre (wireCell own l c T b) q)=height a b := by
  have even : Even (height a b):=by exact ⟨b*2*2^a,by ring⟩
  have room (u v) : adjust (oldLoad own l c u v)≤height a b := by have:=small u v;unfold adjust;split <;> omega
  have e : Fibre (wireCell own l c T b) q ≃ HostClass own l c (height a b) T q.1 q.2 :=
    Equiv.subtypeEquivRight (fun _=>Prod.ext_iff)
  exact (Fintype.card_congr e).trans (all_classes own l c _ T even room _ _)

include ha in
def markPos (q:Cell a r) : (Fin b×Bool)↪Fibre (cell (b:=b)) q where
  toFun k:=⟨marked q k,marked_cell q k⟩
  inj' _ _ h:=marked_injective ha q (congrArg Subtype.val h)

def markCode (k:Fin b×Bool) := 2*k.1.val+k.2.toNat

theorem code_lt (k:Fin b×Bool) : markCode k < 2*b := by
  cases e:k.2 <;> simp [markCode,e]
  omega

theorem code_injective : Function.Injective (markCode (b:=b)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  cases x <;> cases y <;> simp [markCode] at e ⊢ <;> omega

include ha small in
omit [Fintype V] in
theorem budget (q:Cell a r) : 2*b≤halfFill (height a b) (oldLoad own l c q.1 q.2) := by
  have A:=surplus (small q.1 q.2) (four_height (a:=a) (b:=b))
  have L:2≤2^a:=Nat.one_lt_two_pow ha.ne'
  have m:=Nat.mul_le_mul_left b L
  have hh:height a b=b*2^a*4:=by ring
  have hdiv:height a b/4=b*2^a:=by rw [hh,Nat.mul_div_cancel _ (by decide : 0<4)]
  rw [hdiv] at A
  omega

include ha small in
noncomputable def markWire (q:Cell a r) : (Fin b×Bool)↪Fibre (wireCell own l c T b) q where
  toFun k:=
    let i:Fin (halfFill _ (oldLoad own l c q.1 q.2)):=⟨markCode k,(code_lt k).trans_le (budget own l c ha small q)⟩
    let z:=clauseWire own l c _ T q.1 q.2 i
    ⟨z.val,Prod.ext z.property.1 z.property.2⟩
  inj' :=by
    intro x y h
    apply code_injective
    let idx (v:Fin b×Bool) : Fin (halfFill (height a b) (oldLoad own l c q.1 q.2)):=⟨markCode v,(code_lt v).trans_le (budget own l c ha small q)⟩
    have he:clauseWire own l c _ T q.1 q.2 (idx x)=clauseWire own l c _ T q.1 q.2 (idx y):=Subtype.ext (congrArg (fun z:Fibre (wireCell own l c T b) q=>z.val) h)
    exact congrArg Fin.val (clause_injective own l c _ T _ _ he)

include ha small in
noncomputable def place : Seat a r b ≃ (host own l c T b).E :=
  realization (wireCell own l c T b) (wire_count own l c T small) _ (markPos ha) (markWire own l c T ha small)

theorem place_cell (z:Seat a r b) : wireCell own l c T b (place own l c T ha small z)=cell z :=
  realization_cell _ _ _ _ _ z

theorem place_positive (q:Cell a r) (j:Fin b) (e:Bool) :
    Positive (host own l c T b) (place own l c T ha small ((q,(j,0)),extreme a e)) := by
  let z:Seat a r b:=((q,(j,0)),extreme a e)
  let C:=cell z
  have hh:=realization_seat (wireCell own l c T b) (wire_count own l c T small) _ (markPos ha) (markWire own l c T ha small) C (j,e)
  change place own l c T ha small (marked C (j,e))=_ at hh
  rw [show marked C (j,e)=z from quarter_boundary ..] at hh
  change Positive _ (place own l c T ha small z)
  rw [hh]
  exact forced_row own l c (height a b) T _ _ _

#print axioms realization_seat
#print axioms wire_count
#print axioms place_cell
#print axioms place_positive

end Paper7.SourceSeats

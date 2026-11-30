import Paper7.FinitePrecisionSegmentAllocation
import Paper7.FinitePrecisionExposedOrdinary
/-! One four-slot block, on the single full diagonal class, per old
subdivision column. Its two hard incidences occupy slots one and three.
Both incidences of its own fresh signed unit occupy slots zero and two. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal
open SourceSeats ExposureSeats
open scoped Classical
variable {k r b:ℕ} {E:Type} [Fintype E]
def selected (γ:SourceSeats.Word (k+2) r) (room:Fintype.card E≤b*4*2^k):E↪Segment k r b:=
  let e:E↪{w:Segment k r b//cell (seat w 0)=(γ,γ)}:=Classical.choice (Function.Embedding.nonempty_of_card_le (room.trans_eq (segment_card _).symm))
  e.trans (Function.Embedding.subtype _)
theorem selected_class (γ:SourceSeats.Word (k+2) r) (room:Fintype.card E≤b*4*2^k) (e:E):
    cell (seat (selected γ room e) 0)=(γ,γ):=by
  let t:E↪{w:Segment k r b//cell (seat w 0)=(γ,γ)}:=Classical.choice (Function.Embedding.nonempty_of_card_le (room.trans_eq (segment_card _).symm))
  exact (t e).property
variable (slots:E↪Segment k r b)
abbrev Free:={w:Segment k r b//w∉Set.range slots}
def segments:(E⊕Free slots)≃Segment k r b:=
  (Equiv.sumCongr (Equiv.ofInjective slots slots.injective) (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range slots))
variable (core:∀e,Core (cell (seat (slots e) 0)))
include core in
omit [Fintype E] in
theorem swap_free (w:Free slots):swapSeg w.val∉Set.range slots:=by
  rintro ⟨e,he⟩;apply w.property;refine ⟨e,?_⟩
  have h:=swapSeg_core (slots e) (core e);rw [he,swapSeg_twice] at h;exact he.trans h.symm
def opposite:Free slots≃Free slots where
  toFun w:=⟨swapSeg w.val,swap_free slots core w⟩
  invFun w:=⟨swapSeg w.val,swap_free slots core w⟩
  left_inv _:=Subtype.ext (swapSeg_twice _)
  right_inv _:=Subtype.ext (swapSeg_twice _)
def regular:((Free slots×Fin 2)×Bool)≃(Free slots×Fin 4) where
  toFun u:=(if u.2 then opposite slots core u.1.1 else u.1.1,smallOffset (u.1.2,u.2))
  invFun z:=let u:=smallOffset.symm z.2;((if u.2 then (opposite slots core).symm z.1 else z.1,u.1),u.2)
  left_inv z:=by obtain ⟨⟨w,j⟩,s⟩:=z;cases s <;>simp
  right_inv z:=by obtain ⟨⟨j,s⟩,e⟩:=smallOffset.surjective z.2;rcases z with ⟨w,q⟩;dsimp only at e;subst q;cases s <;>simp

abbrev Units:=E⊕(Free slots×Fin 2)
abbrev Wires:=(E×Bool)⊕(Units slots×Bool)
def block:(Bool⊕Bool)≃Fin 4 where
  toFun j:=match j with | .inl false=>1 | .inl true=>3 | .inr false=>0 | .inr true=>2
  invFun j:=match j.val with | 0=>.inr false | 1=>.inl false | 2=>.inr true | _=>.inl true
  left_inv j:=by rcases j with z|z <;>cases z <;>rfl
  right_inv j:=by fin_cases j <;>rfl
def classify:Wires slots≃(E×(Bool⊕Bool))⊕((Free slots×Fin 2)×Bool) where
  toFun x:=match x with | .inl (e,s)=>.inl (e,.inl s) | .inr (.inl e,s)=>.inl (e,.inr s) | .inr (.inr q,s)=>.inr (q,s)
  invFun x:=match x with | .inl (e,.inl s)=>.inl (e,s) | .inl (e,.inr s)=>.inr (.inl e,s) | .inr (q,s)=>.inr (.inr q,s)
  left_inv x:=by rcases x with ⟨e,s⟩|⟨e|q,s⟩ <;>rfl
  right_inv x:=by rcases x with ⟨e,s|s⟩|⟨q,s⟩ <;>rfl
def regroup:((E×Fin 4)⊕(Free slots×Fin 4))≃((E⊕Free slots)×Fin 4) where
  toFun x:=match x with | .inl (e,j)=>(.inl e,j) | .inr (v,j)=>(.inr v,j)
  invFun x:=match x with | (.inl e,j)=>.inl (e,j) | (.inr v,j)=>.inr (v,j)
  left_inv x:=by cases x <;>rfl
  right_inv x:=by rcases x with ⟨e|w,j⟩ <;>rfl
def positions:Wires slots ≃ Seat (k+2) r b:=
  (classify slots).trans ((Equiv.sumCongr (Equiv.prodCongr (Equiv.refl E) block) (regular slots core)).trans
    ((regroup slots).trans ((Equiv.prodCongr (segments slots) (Equiv.refl _)).trans (splitSeat k r b))))
omit [Fintype E] in
theorem old (e:E) (s:Bool):positions slots core (.inl (e,s))=seat (slots e) (block (.inl s)):=rfl
omit [Fintype E] in
theorem unit_ (e:E) (s:Bool):positions slots core (.inr (.inl e,s))=seat (slots e) (block (.inr s)):=rfl
omit [Fintype E] in
theorem spare (v:Free slots) (j:Fin 2) (s:Bool):positions slots core (.inr (.inr (v,j),s))=
    seat (regular slots core ((v,j),s)).1.val (regular slots core ((v,j),s)).2:=rfl
end Paper7.OrdinaryMenuDiagonal
#print axioms Paper7.OrdinaryMenuDiagonal.positions

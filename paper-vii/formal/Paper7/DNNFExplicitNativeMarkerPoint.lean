import Paper7.DNNFExplicitNativeFullSeats
import Paper7.PermissionBareSegmentAddress

/-! Every marker-side row comes from one actual physical packet and
slot. Flattening the signed component and the side gives every row
of the second half of the common endpoint table. -/
noncomputable section
namespace Paper7.DNNF.Explicit.CanonicalHost.MarkerPoint
open SourceSeats MarkerBatch MarkerHost NativeLayout NativeSeatWords
structure Point (a h:ℕ) where
  page:Cell a 64
  group:Fin h
  slot:Slot a
  mask:Vec a
  leading:Bit
  tail:Vec a

section Abstract
variable {a h:ℕ}

def key (p:Point a h):Fin (MarkedSeats.blocks a 64 h):=(MarkedSeats.key a 64 h).symm (p.page,p.group)
def wire (p:Point a h):Units (MarkedSeats.blocks a 64 h) a×Bool:=port (key p) p.slot (p.mask,p.leading,p.tail)
def zeroWord (p:Point a h):Vec a:=NativeMarker.normal (encode p.slot) (p.leading,p.tail)
def positive (p:Point a h):Bool:=decide (dot p.mask (zeroWord p)=0)

theorem unit_num (p:Point a h):
    (NativeMarker.componentNum a h (wire p).1).val=
      NativeMarker.tuple (((finFunctionFinEquiv p.page.2).val*64^a+(finFunctionFinEquiv p.page.1).val)*h+p.group.val)
        p.slot.val (NativeMarker.vectorNum a p.mask).val (NativeMarker.vectorNum a (zeroWord p)).val (2^a):=by
  let u:=(wire p).1
  have eq:NativeMarker.unitKey u=(key p,p.slot,p.mask,zeroWord p):=NativeMarker.port_key ..
  have h:=NativeMarker.component_value (NativeMarker.unitKey u);rw [Equiv.symm_apply_apply,eq] at h
  exact h.trans (by rw [key,NativeMarker.block_value])
theorem side_ (p:Point a h):(wire p).2=decide (dot p.mask (zeroWord p)=p.leading):=NativeMarker.physical_side ..
theorem sign_ (p:Point a h):polarity (wire p).1=positive p:=by
  let u:=(wire p).1
  have eq:NativeMarker.unitKey u=(key p,p.slot,p.mask,zeroWord p):=NativeMarker.port_key ..
  have h:=NativeMarker.sign (NativeMarker.unitKey u);rw [Equiv.symm_apply_apply,eq] at h;exact h

theorem recover_lead (p:Point a h):((wire p).2.toNat+(positive p).toNat)%2=p.leading.val:=by
  rw [side_,positive]
  rcases bit_cases (dot p.mask (zeroWord p)) with e|e <;>rcases bit_cases p.leading with q|q <;>rw [e,q] <;>decide

theorem recover_tail (p:Point a h):NativeMarker.normal (encode p.slot) (p.leading,zeroWord p)=p.tail:=by
  rcases bit_cases p.leading with z|z
  · simp [zeroWord,NativeMarker.normal,z]
  · simp [zeroWord,NativeMarker.normal,z,NativeMarker.plus_twice]

theorem covered (u:Units (MarkedSeats.blocks a 64 h) a×Bool):∃p:Point a h,wire p=u:=by
  obtain ⟨⟨g,x,b,f,t⟩,at_⟩:=(MarkedSeats.portEquiv (a:=a) (r:=64) (h:=h)).surjective u
  let pg:=MarkedSeats.key a 64 h g
  let p:Point a h:=⟨pg.1,pg.2,x,b,f,t⟩
  have same:key p=g:=(MarkedSeats.key a 64 h).symm_apply_apply _
  exact ⟨p,(congrArg (fun tag=>port tag x (b,f,t)) same).trans at_⟩

end Abstract

def seatOf_ (N:ℕ) (p:Point (a N) (h N)):=NativeSeatWords.marked (a N) (h N) (by unfold a;omega)
  p.page p.group (p.mask,p.leading,p.tail) p.slot

def idx (N:ℕ):marker N×Bool≃Fin (2*S N):=(((NativeMarker.componentNum _ _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv).trans
  (finCongr (by rw [marker_count];ring))

theorem numbered (N:ℕ) (u:marker N×Bool):
    (idx N u).val=2*(NativeMarker.componentNum _ _ u.1).val+u.2.toNat:=by
  obtain ⟨x,b⟩:=u;cases b <;>change _+2*_=2*_+_ <;>rw [Nat.add_comm] <;>rfl

def place (N:ℕ) (u:marker N×Bool):Seat (a N) 64 (NativeLayout.pages N):=
  (MarkedSeats.splitSeats (NativeMarker.split (a N) (h N) (by unfold a;omega))).symm (.inr (MarkedSeats.portEquiv.symm u))
theorem realized (N:ℕ) (p:Point (a N) (h N)):place N (wire p)=seatOf_ N p:=by
  change (MarkedSeats.splitSeats _).symm (.inr (MarkedSeats.portEquiv.symm (MarkedSeats.portEquiv (key p,p.slot,(p.mask,p.leading,p.tail)))))=_
  rw [Equiv.symm_apply_apply]
  change (( (MarkedSeats.key _ _ _ (key p)).1, (NativeMarker.split _ _ _).symm (.inr ((MarkedSeats.key _ _ _ (key p)).2,(p.mask,p.leading,p.tail)))),p.slot)=_
  rw [key,Equiv.apply_symm_apply];rfl

end Paper7.DNNF.Explicit.CanonicalHost.MarkerPoint
#print axioms Paper7.DNNF.Explicit.CanonicalHost.MarkerPoint.realized
#print axioms Paper7.DNNF.Explicit.CanonicalHost.MarkerPoint.unit_num

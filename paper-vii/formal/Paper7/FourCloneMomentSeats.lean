import Paper7.NativeGraphPacketPlacement
/-! The cell list is in original edge order inside each of two
classes. Both extreme positions of every packet copy are filled
before any interior position, from the matching part of the list.
All remaining real wires keep their cell and all holes are padding. -/
namespace Paper7.FourCloneMoment.Seats
open NativePhysicalSlots SourceSeats
open scoped BigOperators
variable {E a h:ℕ} {C:Type} [DecidableEq C]
def mask (tag:Fin E→C) (c:C) (m:Fin E→Bool) (b:Bool) (i:Fin E):Bool:=decide (tag i=c ∧ m i=b)
def ordered (tag:Fin E→C) (c:C) (m:Fin E→Bool):List (Fin E):=slots (mask tag c m true)++slots (mask tag c m false)
theorem member_ (tag:Fin E→C) (c:C) (m:Fin E→Bool) (e:Fin E):e∈ordered tag c m ↔ tag e=c:=by
  cases eq_:m e <;>simp [ordered,member,mask,eq_]
theorem unique (tag:Fin E→C) (c:C) (m:Fin E→Bool):(ordered tag c m).Nodup:=by
  rw [ordered,List.nodup_append]
  refine ⟨(List.nodup_finRange _).filter _,(List.nodup_finRange _).filter _,?_⟩
  intro i one j two eq_;subst j
  have h:tag i=c ∧ m i=true:=of_decide_eq_true ((member (mask tag c m true) i).mp one)
  have f:tag i=c ∧ m i=false:=of_decide_eq_true ((member (mask tag c m false) i).mp two)
  exact Bool.noConfusion (f.2.symm.trans h.2)
def firstCount (tag:Fin E→C) (c:C) (m:Fin E→Bool):=(slots (mask tag c m true)).length
theorem first_values (tag:Fin E→C) (c:C) (m:Fin E→Bool) (j:ℕ) (early:j<firstCount tag c m):
    ∃e:Fin E,(ordered tag c m)[j]?=some e ∧ tag e=c ∧ m e=true:=by
  let xs:=slots (mask tag c m true)
  have he:j<xs.length:=early
  let e:=xs[j]
  have belongs:e∈xs:=List.getElem_mem he
  have ok:tag e=c ∧ m e=true:=of_decide_eq_true ((member _ _).mp belongs)
  exact ⟨e,by rw [ordered,List.getElem?_append_left he,List.getElem?_eq_getElem he],ok⟩
def turn (a:ℕ) (alive:0<a):Slot a≃Slot a:=
  Equiv.swap (⟨1,Nat.one_lt_two_pow alive.ne'⟩:Slot a) (extreme a true)
def code (a h:ℕ) (alive:0<a):(Slot a×Fin h)≃Fin (2^a*h):=((turn a alive).prodCongr (Equiv.refl _)).trans finProdFinEquiv
theorem extremes (alive:0<a) (i:Fin h) (b:Bool):(code a h alive (extreme a b,i)).val<2*h:=by
  have q:1<2^a:=Nat.one_lt_two_pow alive.ne'
  have zero:(⟨0,Nat.two_pow_pos a⟩:Slot a)≠⟨1,q⟩:=by intro eq_;have e:=congrArg Fin.val eq_;exact Nat.zero_ne_one e
  have last:(⟨0,Nat.two_pow_pos a⟩:Slot a)≠extreme a true:=by intro h;have t:=congrArg Fin.val h;change 0=2^a-1 at t;omega
  cases b
  · change i.val+h*(Equiv.swap (⟨1,q⟩:Slot a) (extreme a true) ⟨0,Nat.two_pow_pos a⟩).val<_
    rw [Equiv.swap_apply_of_ne_of_ne zero last];change i.val+h*0<2*h;have:=i.isLt;omega
  · change i.val+h*(Equiv.swap (⟨1,q⟩:Slot a) (extreme a true) (extreme a true)).val<_
    rw [Equiv.swap_apply_right];change i.val+h*1<2*h;have:=i.isLt;omega
def at_ (tag:Fin E→Cell a 64) (m:Fin E→Bool) (alive:0<a)
    (p:Cell a 64×Fin h) (slot:Slot a):Option (Fin E):=
  (ordered tag (SourceSeats.turn slot p.1) m)[(code a h alive (slot,p.2)).val]?
theorem endpoints (tag:Fin E→Cell a 64) (m:Fin E→Bool) (alive:0<a)
    (many:∀c,2*h≤firstCount tag c m) (p:Cell a 64×Fin h) (b:Bool):
    ∃e:Fin E,at_ tag m alive p (extreme a b)=some e ∧ tag e=SourceSeats.turn (extreme a b) p.1 ∧ m e=true:=
  first_values tag _ m _ ((extremes alive p.2 b).trans_le (many _))
end Paper7.FourCloneMoment.Seats
#print axioms Paper7.FourCloneMoment.Seats.endpoints

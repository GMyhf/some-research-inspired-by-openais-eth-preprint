import Paper7.FinitePrecisionSegmentAllocation
import Paper7.FinitePrecisionExposedReturns

/-! The complete physical wire bijection of the exposing array. Each
reserved pair of four-seat segments contains two original wires and
the two endpoints of each of three existing signed components. -/

namespace Paper7.ExposureSeats

open SourceSeats
attribute [local instance] Classical.propDecidable

/-- The full eight-entry placement table for one old incidence. -/
def reservedSlots : (Bool ⊕ (Fin 3×Bool)) ≃ (Bool×Fin 4) where
  toFun z:=match z with
    | .inl false=>(false,1)
    | .inl true=>(true,3)
    | .inr (j,s)=>match j.val,s with
      | 0,false=>(false,0)
      | 0,true=>(true,2)
      | 1,false=>(true,0)
      | 1,true=>(false,2)
      | _,false=>(true,1)
      | _,true=>(false,3)
  invFun z:=match z.1,z.2.val with
    | false,0=>.inr (0,false)
    | false,1=>.inl false
    | false,2=>.inr (1,true)
    | false,_=>.inr (2,true)
    | true,0=>.inr (1,false)
    | true,1=>.inr (2,false)
    | true,2=>.inr (0,true)
    | true,_=>.inl true
  left_inv z:=by rcases z with s|⟨j,s⟩;cases s <;> rfl;fin_cases j <;> cases s <;> rfl
  right_inv z:=by rcases z with ⟨s,j⟩;fin_cases j <;> cases s <;> rfl

variable {k r b:ℕ} {E:Type} (slots:E×Bool ↪ Segment k r b)
variable (good:∀e,Core (cell (seat (slots e) 0)))

abbrev Units := (E×Fin 3) ⊕ (Vacant slots×Fin 2)
abbrev Wires := (E×Bool) ⊕ (Units slots×Bool)

def classify : Wires slots ≃ (E×(Bool⊕(Fin 3×Bool))) ⊕ ((Vacant slots×Fin 2)×Bool) where
  toFun z:=match z with
    | .inl (e,s)=>.inl (e,.inl s)
    | .inr (.inl (e,j),s)=>.inl (e,.inr (j,s))
    | .inr (.inr w,s)=>.inr (w,s)
  invFun z:=match z with
    | .inl (e,.inl s)=>.inl (e,s)
    | .inl (e,.inr (j,s))=>.inr (.inl (e,j),s)
    | .inr (w,s)=>.inr (.inr w,s)
  left_inv z:=by rcases z with ⟨e,s⟩|⟨u|w,s⟩ <;> rfl
  right_inv z:=by rcases z with ⟨e,s|⟨j,s⟩⟩|⟨w,s⟩ <;> rfl

def regroup : ((E×(Bool×Fin 4))⊕(Vacant slots×Fin 4)) ≃ (((E×Bool)⊕Vacant slots)×Fin 4) where
  toFun z:=match z with
    | .inl (e,s,j)=>(.inl (e,s),j)
    | .inr (w,j)=>(.inr w,j)
  invFun z:=match z with
    | (.inl (e,s),j)=>.inl (e,s,j)
    | (.inr w,j)=>.inr (w,j)
  left_inv z:=by cases z <;> rfl
  right_inv z:=by rcases z with ⟨q|q,j⟩ <;> rfl

noncomputable def positions : Wires slots ≃ Seat (k+2) r b :=
  (classify slots).trans ((Equiv.sumCongr (Equiv.prodCongr (Equiv.refl E) reservedSlots)
    (regular slots good)).trans ((regroup slots).trans
      ((Equiv.prodCongr (segments slots) (Equiv.refl _)).trans (splitSeat k r b))))

theorem positions_old (e:E) (s:Bool) : positions slots good (.inl (e,s))=
    seat (slots (e,(reservedSlots (.inl s)).1)) (reservedSlots (.inl s)).2 := rfl

theorem positions_special (e:E) (j:Fin 3) (s:Bool) :
    positions slots good (.inr (.inl (e,j),s))=
    seat (slots (e,(reservedSlots (.inr (j,s))).1)) (reservedSlots (.inr (j,s))).2 := rfl

theorem positions_regular (w:Vacant slots) (j:Fin 2) (s:Bool) :
    positions slots good (.inr (.inr (w,j),s))=
      seat (regular slots good ((w,j),s)).1.val (regular slots good ((w,j),s)).2 := rfl

#print axioms reservedSlots
#print axioms positions

end Paper7.ExposureSeats

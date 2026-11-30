import Paper7.DegreeThreePlaneAddressInitial
import Paper7.DegreeThreePlanePhaseRails

/-! The physical edge-state invariant advances at each original occurrence.
A clause port is read while it is still untouched. Old rails either retain
their names or acquire precisely the tested crossing ordinal. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Address
open PlaneDrawing.Numeric
open scoped Classical
variable {p:Input}
theorem fits_step (t:A p) (H:Fits p t.val (labels p t.val) (old p t.val)):
    Fits p (t.val+1) (labels p (t.val+1)) (old p (t.val+1)):=by
  rw [labels_succ,old_succ]
  let W:=Base.wired p.n p.m
  let i:=order p t
  let q:=Occurrence.item p.T i
  let s:=state p (labels p t.val)
  let P:=presented p (labels p t.val)
  let xs:=typedCrossings p t
  have no:xs.Nodup:=Schedule.unique_ ..
  have size:P.code.m=sizeAt p t.val:=H.slots
  have count_:xs.length=C p i:=coord_count p t
  constructor
  · change (Phase.next s P q xs).code.m=_
    rw [Phase.size,size,count_,size_succ]
  · intro v
    let e:=W.signal (.inl v)
    have left_:e=W.signal q.val.1 ↔ Compiler.owner p i=v:=by
      change W.signal (.inl v)=W.signal (.inl (Compiler.owner p i)) ↔ _
      rw [W.signal.injective.eq_iff,Sum.inl.injEq,eq_comm]
    have right_:e≠W.signal q.val.2:=fun h=>Sum.noConfusion (W.signal.injective h)
    change Phase.port (Growing.add s q xs) (Phase.next s P q xs) e=_
    rw [Phase.ports s P q xs no e,if_neg right_,owner_succ]
    by_cases use:Compiler.owner p i=v
    · rw [if_pos (left_.mpr use),if_pos use,size,count_]
    · rw [if_neg (fun h=>use (left_.mp h)),if_neg use];exact H.owners v
  · intro a later
    let e:=W.signal (.inr (finProdFinEquiv.symm a))
    have left_:e≠W.signal q.val.1:=fun h=>Sum.noConfusion (W.signal.injective h)
    have ne:a≠i:=by
      rintro rfl
      have ri:rank p i=t:=rank_order p t
      rw [ri] at later;omega
    have right_:e≠W.signal q.val.2:=fun h=>ne (finProdFinEquiv.symm.injective (Sum.inr.inj (W.signal.injective h)))
    change Phase.port (Growing.add s q xs) (Phase.next s P q xs) e=_
    rw [Phase.ports s P q xs no e,if_neg left_,if_neg right_]
    exact H.clauses a (by omega)
  · intro j;refine Fin.cases ?_ (fun j=>?_) j
    · intro _ r
      change Phase.rail (Growing.add s q xs) (Phase.next s P q xs) (0:Fin ((labels p t.val).length+1)) r=rail p (t.val+1) i r
      rw [Phase.freshRail,size,count_,fresh_rail]
    · intro _ r
      change Phase.rail (Growing.add s q xs) (Phase.next s P q xs) j.succ r=rail p (t.val+1) (idAt p t.val j) r
      rw [rail_succ]
      by_cases hit:j∈xs
      · have cut:cuts p i (idAt p t.val j):=(coord_mem p t j).mp hit
        rw [if_pos cut]
        obtain ⟨z,eq⟩:=List.mem_iff_get.mp hit
        subst j
        have pos:=coord_index p t z
        change offset p (order p t) (idAt p t.val (xs.get z))=z.val at pos
        calc
          _=P.code.m+4*(4*z.val+r.val)+(if r.val%2=1 then 3 else 0):=Phase.oldRailHit s P q xs no z r
          _=_:=by rw [size,pos]
      · rw [if_neg (fun h=>hit ((coord_mem p t j).mpr h)),Phase.oldRailMiss s P q xs no j r hit]
        exact H.tracks j (by simpa only [labels,List.length_map] using j.isLt) r
theorem fits_all (p:Input) (t:ℕ) (room:t≤Compiler.count p):Fits p t (labels p t) (old p t):=by
  induction t with
  | zero=>exact fits_zero p
  | succ t ih=>exact fits_step ⟨t,room⟩ (ih (Nat.le_of_succ_le room))
end Paper7.DegreeThreeHamiltonian.PlaneCross.Address
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Address.fits_all


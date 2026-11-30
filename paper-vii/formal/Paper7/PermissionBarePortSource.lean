import Paper7.PermissionBarePortLookup

/-! Instantiate every printed endpoint from the same real occupied
and vacant banks. This interface fixes the typed slot embedding and
identifies the two integer enumerations by their measured segment
serials. The program itself reads only the seven public dimensions
and the original allocated memory. -/
namespace Paper7.PermissionBarePortSource
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open SourceSeats ExposureSeats PermissionExposedFirstFit PermissionBareSegmentAddress
open PermissionBarePhysicalField PermissionBarePortNumber PermissionBareSeedFields
open PermissionBarePortField PermissionBareVacantProgram PermissionBareRecordRelation
open PermissionBareRecordState PermissionBareVacancyLookup PermissionBareVacantRows
open PermissionBareWholeSlots PermissionExposedCompactRank

def rename_ {E:Type} (old:Fin K≃E) {sl:E×Bool↪Segment k 64 b} (unused:Fin F≃Vacant sl):
    Port K F≃Wires sl:=(Equiv.sumCongr (old.prodCongr (Equiv.refl Bool))
       ((Equiv.sumCongr (old.prodCongr (Equiv.refl (Fin 3))) (unused.prodCongr (Equiv.refl (Fin 2)))).prodCongr (Equiv.refl Bool)))

noncomputable def value {E:Type} (old:Fin K≃E) {slots_:E×Bool↪Segment k 64 b}
    (good:∀p,Core (cell (seat (slots_ p) 0))) (unused:Fin F≃Vacant slots_) (rev:Bool) (p:Port K F):ℕ:=
  addr (orient rev (positions slots_ good (rename_ old unused p)))

theorem indexed (rev:Bool) (v:Fin 7→ℕ) (m:ℤ→Bool) (K:ℕ) {k b:ℕ} (es:ℕ→Pair (labels k))
    (k_:count.eval v=K) (qq:bins.eval v=labels k) (rr:slots.eval v=reserveCount k b)
    {E:Type} (old:Fin K≃E) (sl:E×Bool↪Segment k 64 b) (good:∀p,Core (cell (seat (sl p) 0)))
    (unused:Fin F≃Vacant sl)
    (run:all v (labels k) (reserveCount k b) K es m)
    (fit:∀i:Fin K,∀a,ordinal (reserveCount k b) es i.val a<reserveCount k b)
    (names:∀i:Fin K,∀a,seed (sl (old i,a))=wire (reserveCount k b) es (reserveCount k b) (i.val,a))
    (free:∀j:Fin F,vacant (reserveCount k b) K es (reserveCount k b) (seed (unused j).val)=true ∧
      rank (vacant (reserveCount k b) K es (reserveCount k b)) (seed (unused j).val)=j.val)
    (t:Tag) (i:Fin (extent K F t)):
    Exact (port rev t) (extend v i.val) m (top.eval v) (value old good unused rev (at_ K F t i)):=by
  let R:=reserveCount k b;let q:=labels k
  have size:n₀.eval v=64^(k+2)*64^(k+2)*R:=by
    have h:=(sizes v).2.1;rw [qq,rr,←DNNF.Explicit.NativeLayout.full_count] at h;exact h
  have chosen (i:Fin K) (side:Bool):
      Exact (occupied side) (extend v i.val) m (top.eval v) (seed (sl (old i,side))):=by
    rw [names]
    have small:wire R es R (i.val,side)<n₀.eval v:=by rw [←names,size];exact (DNNF.Explicit.NativeLayout.segmentID _ _ (sl (old i,side))).isLt
    have lim:PermissionBareWireReads.cut (start.eval v) K q R≤top.eval v:=by
      dsimp only [q,R];rw [←k_,←qq,←rr,←(sizes v).1];exact (frontiers v).1.trans (frontiers v).2
    have phys:=old_at start.up count.up bins.up slots.up n₀.up index side (extend v i.val) m (top.eval v) q es
      ((Term.lifted ..).trans qq) (by rw [index_value,Term.lifted,k_];exact i.isLt)
      (by rw [Term.lifted,Term.lifted,Term.lifted,k_,rr];exact lim)
      (by rw [Term.lifted,Term.lifted,Term.lifted,k_,rr];exact run.1)
      (by rw [Term.lifted,rr,index_value];exact fit i side)
      (by rw [Term.lifted,rr,index_value,Term.lifted];exact small)
    simpa only [occupied,Term.lifted,rr,index_value] using phys
  have vacancy_ (j:Fin F):
      Exact emptySlot (extend v j.val) m (top.eval v) (seed (unused j).val):=by
    let f:=vacant R K es R;let u:=(unused j).val
    have bound:seed u<n₀.eval v:=by rw [size];exact (DNNF.Explicit.NativeLayout.segmentID _ _ u).isLt
    exact free_at after_.up n₀.up index _ m _ f _ (by simpa only [Term.lifted] using run.2.1)
      (by rw [Term.lifted,Term.lifted,(sizes v).2.2.2.1];exact (frontiers v).2)
      (by rwa [Term.lifted]) (free j).1 (by rw [index_value];exact (free j).2.symm)
  cases t with
  | old side=>
    exact reserved rev (.old side) (sl (old i,(reservedSlots (.inl side)).1)) v i.val m _ qq rr rfl (chosen ..)
  | special j side=>
    exact reserved rev (.special j side) (sl (old i,(reservedSlots (.inr (j,side))).1)) v i.val m _ qq rr rfl (chosen ..)
  | free j side=>exact regular rev j side sl good (unused i) v i.val m _ qq rr (vacancy_ i)

end Paper7.PermissionBarePortSource
#print axioms Paper7.PermissionBarePortSource.indexed

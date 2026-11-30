import Paper7.DegreeThreePlaneAddressCrossings
import Paper7.DegreeThreePlaneTrace

/-! At every chronological prefix the finite edge names in the true graph
are compared with the original variable, clause, and four-rail addresses.
This invariant uses the actual scheduled presentation and its edge map. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Address
open PlaneDrawing.Numeric
open scoped Classical
abbrev state (p:Input) (ps:List (Occurrence.Label p.n p.m)):=Schedule.build (Base.wired p.n p.m) Occurrence.target ps
abbrev presented (p:Input) (ps:List (Occurrence.Label p.n p.m)):=Presentation.schedule (base p.n p.m) Occurrence.target ps
def port (p:Input) (ps:List (Occurrence.Label p.n p.m)) (l:Base.Label p.n p.m):ℕ:=
  (presented p ps).view.e ((state p ps).ports ((Base.wired p.n p.m).signal l))
def track (p:Input) (ps:List (Occurrence.Label p.n p.m)) (j:Fin ps.length) (r:Fin 4):ℕ:=
  (presented p ps).view.e ((state p ps).tracks (j,r))
structure Fits (p:Input) (t:ℕ) (ps:List (Occurrence.Label p.n p.m)) (ids:List (A p)):Prop where
  slots:(presented p ps).code.m=sizeAt p t
  owners:∀v,port p ps (.inl v)=ownerSlot p t v
  clauses:∀i:A p,t≤(rank p i).val→port p ps (.inr (finProdFinEquiv.symm i))=clauseSlot p i
  tracks:∀(j:Fin ps.length) (hj:j.val < ids.length) (r:Fin 4),track p ps j r=rail p t (ids[j.val]'hj) r
theorem fits_empty (p:Input):Fits p 0 [] [] where
  slots:=by
    change Initial.M p.n p.m=sizeAt p 0
    rw [initial_size]
    unfold firstM baseN Initial.M Base.N;omega
  owners v:=by
    rw [initial_owner]
    change (Initial.edgeIds p.n p.m (.inr (.inl v))).val=_
    rw [Initial.variable_address];unfold baseN Base.N;omega
  clauses i _:=by
    change (Initial.edgeIds p.n p.m (Base.signal (.inr (finProdFinEquiv.symm i)))).val=_
    unfold clauseSlot Initial.record
    simp only [Equiv.symm_apply_apply]
  tracks j:=Fin.elim0 j
theorem fits_zero (p:Input):Fits p 0 (labels p 0) (old p 0):=by
  simpa only [labels_nil,old,List.take_zero,List.reverse_nil] using fits_empty p
theorem coord_count (p:Input) (t:A p):(typedCrossings p t).length=C p (order p t):=by
  have h:=congrArg List.length (mapped_crossings t)
  simpa only [List.length_map,crossing_count] using h
theorem coord_index (p:Input) (t:A p) (k:Fin (typedCrossings p t).length):
    offset p (order p t) (idAt p t.val (typedCrossings p t)[k.val])=k.val:=by
  let i:=order p t
  have h:=mapped_crossings t
  let j:Fin (crossings p i).length:=⟨k.val,by rw [←h,List.length_map];exact k.isLt⟩
  have eq_:(crossings p i)[j.val]=idAt p t.val (typedCrossings p t)[k.val]:=by
    have e:=List.getElem_of_eq h (i:=k.val) (by simpa only [List.length_map] using k.isLt)
    simpa only [List.getElem_map] using e.symm
  rw [←eq_];exact crossing_offset _ j
theorem coord_mem (p:Input) (t:A p) (j:Fin (labels p t.val).length):
    j∈typedCrossings p t ↔ cuts p (order p t) (idAt p t.val j):=by
  rw [←mem_crossings,←mapped_crossings]
  exact (List.mem_map_of_injective (id_inj p t.val)).symm
end Paper7.DegreeThreeHamiltonian.PlaneCross.Address
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Address.fits_zero
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Address.coord_index


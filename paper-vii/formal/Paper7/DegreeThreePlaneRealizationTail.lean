import Paper7.DegreeThreePlaneRealizationEvents
import Paper7.DegreeThreePlaneAnchor

/-! Each unfinished wire starts at its last real switch outlet strictly
before the current board cut, or at its original half-ladder if it has
never switched. All intervening columns are certified free of meetings. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
open PlaneCross OuterSkeleton
open scoped Classical
open Finset
variable {p:PlaneCross.Address.Input}
def anchor (p:PlaneCross.Address.Input) (c:Col p) (w:Time p) (right:Bool) (r:Fin 4):Bank p:=
  .inside c (Anchor.hub (oldSide p c w) right r)
def history (p:PlaneCross.Address.Input) (cutoff:ℕ) (w:Time p):Finset (Col p):=
  univ.filter (fun c=>c.val<cutoff ∧ meets p c w)
@[simp] theorem history_mem (cutoff:ℕ) (w:Time p) (c:Col p):c∈history p cutoff w ↔ c.val<cutoff ∧ meets p c w:=by simp [history]
def tail (p:PlaneCross.Address.Input) (cutoff:ℕ) (w:Time p) (r:Fin 4):Bank p:=
  if h:(history p cutoff w).Nonempty then anchor p ((history p cutoff w).max' h) w true r else .half false w r
theorem first_gap {cutoff:ℕ} {w:Time p} (none:¬(history p cutoff w).Nonempty):
    (∀c:Col p,c.val<cutoff→¬meets p c w) ∧ ∀r,tail p cutoff w r=.half false w r:=
  ⟨fun c lt meet=>none ⟨c,(history_mem ..).mpr ⟨lt,meet⟩⟩,by intro r;rw [tail,dif_neg none]⟩
theorem last_gap {cutoff:ℕ} {w:Time p} (seen:(history p cutoff w).Nonempty):
    let c:=(history p cutoff w).max' seen
    c.val<cutoff ∧ meets p c w ∧ (∀d:Col p,c<d→d.val<cutoff→¬meets p d w) ∧ ∀r,tail p cutoff w r=anchor p c w true r:=by
  let c:=(history p cutoff w).max' seen
  have mem: c.val<cutoff ∧ meets p c w:=(history_mem ..).mp (Finset.max'_mem _ seen)
  exact ⟨mem.1,mem.2,fun d h lt hit=>(not_le_of_gt h) (Finset.le_max' _ d ((history_mem ..).mpr ⟨lt,hit⟩)),
    fun r=>by rw [tail,dif_pos seen]⟩
theorem tail_update {cutoff:ℕ} {w:Time p} (c:Col p) (hit:meets p c w) (within:c.val<cutoff)
    (none:∀d:Col p,c<d→d.val<cutoff→¬meets p d w) (r:Fin 4):tail p cutoff w r=anchor p c w true r:=by
  have mem:c∈history p cutoff w:=(history_mem ..).mpr ⟨within,hit⟩
  have seen:(history p cutoff w).Nonempty:=⟨c,mem⟩
  have top:=Finset.max'_mem _ seen
  have eq_:(history p cutoff w).max' seen=c:=le_antisymm (by
    by_contra! later
    have e:=(history_mem ..).mp top
    exact none _ later e.1 e.2) (Finset.le_max' _ _ mem)
  rw [tail,dif_pos seen,eq_]
theorem tail_step {w:Time p} {c:Col p} (hit:meets p c w) (r:Fin 4):tail p (c.val+1) w r=anchor p c w true r:=
  tail_update c hit (Nat.lt_succ_self _) (fun d lt cap=>by have h:c.val < d.val:=lt;omega) r
theorem tail_quiet {a b:ℕ} (ord:a≤b) {w:Time p} (none:∀c:Col p,a≤c.val→c.val<b→¬meets p c w) (r:Fin 4):
    tail p b w r=tail p a w r:=by
  have same:history p b w=history p a w:=by
    ext c;rw [history_mem,history_mem]
    constructor
    · rintro ⟨lt,hit⟩;exact ⟨lt_of_not_ge (fun lower=>none c lower lt hit),hit⟩
    · exact fun h=>⟨h.1.trans_le ord,h.2⟩
  unfold tail;rw [same]
theorem phase_of (t:PlaneCross.Address.A p) (c:Col p) (start:width p t.val≤c.val) (stop:c.val<width p (t.val+1)):
    ∃z:Cross p t,column p ⟨t,z⟩=c:=by
  rw [width_succ] at stop
  let z:Cross p t:=⟨c.val-width p t.val,by omega⟩
  exact ⟨z,Fin.ext (show width p t.val+(c.val-width p t.val)=c.val by omega)⟩
theorem before_phase {c:Col p} {t:PlaneCross.Address.A p} (early:c.val<width p t.val):((events p).symm c).1 < t :=by
  obtain ⟨e,rfl⟩:=(events p).surjective c
  rw [Equiv.symm_apply_apply]
  by_contra! late
  have h:=(width_mono p late e.1.isLt.le).trans (col_ge e.1 e.2)
  exact (not_lt_of_ge h) early
theorem unopened (t:PlaneCross.Address.A p) (c:Col p) (early:c.val<width p t.val):¬meets p c (clock p t):=by
  have q:=before_phase early
  obtain ⟨e,rfl⟩:=(events p).surjective c
  rw [Equiv.symm_apply_apply] at q
  intro hit;rcases (meets_column p e _).mp hit with fresh|old
  · exact (ne_of_lt q) (Fin.ext (congrArg (Fin.val : Time p→ℕ) fresh))
  · have h:(oldWire p e).val<((newWire p e).val):=earlier_wire p e
    rw [old] at h;change t.val<e.1.val at h;exact (not_lt_of_ge h.le q)
theorem initial_tail (t:PlaneCross.Address.A p) (r:Fin 4):tail p (width p t.val) (clock p t) r=.half false (clock p t) r:=by
  apply (first_gap (p:=p) (cutoff:=width p t.val) (w:=clock p t) ?_).2
  rintro ⟨c,mem⟩;have h:=(history_mem ..).mp mem;exact unopened t c h.1 h.2
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.last_gap
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.initial_tail


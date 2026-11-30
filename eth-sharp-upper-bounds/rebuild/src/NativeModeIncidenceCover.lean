import NativeModeSourceEdges
import NativeModeSourceIncidence
import NativeBucketAccounting
import NativeModeFoundation

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeSourceCount
open NativeBucket.Width.Menu (Slot sAt leftOwner rightOwner actual_filter)
open NativeBucket.Width.NativeModeMetadata (Mode)
open NativeBucket

abbrev BlockPos (m : Mode) :=
  Σ q : Slot m.a, Fin (sAt m.a m.d q).b.Ngh

def rawAt (m : Mode) (c : BlockPos m) :=
  (sAt m.a m.d c.1).b.ordered.get (Fin.cast (ordered_count _).symm c.2)

theorem rawAt_mem (m : Mode) (p : BlockPos m) :
    rawAt m p∈(sAt m.a m.d p.1).b.ordered := List.get_mem ..

theorem ordered_iff_own (m : Mode) (q : Slot m.a) (e : Incidence m.a.q) :
    (e.val.1.val,e.val.2) ∈ (sAt m.a m.d q).b.ordered ↔
      (leftOwner m.a e.val.1,rightOwner m.a e.val.2)=q := by
  let r := (sAt m.a m.d q).b
  change (e.val.1.val,e.val.2)∈listFrom 0 r.cells ↔ _
  rw [listFrom_edges_iff]
  have eq := cells_length r
  let t : Fin r.cells.length := Fin.cast eq.symm e.val.1
  have exactlyAt : (∃ u : Fin r.cells.length,
      e.val.1.val=0+u.val ∧ e.val.2∈r.cells.get u) ↔ e.val.2∈r.cells.get t := by
    constructor
    · rintro ⟨u,i,h⟩
      have id : u=t := Fin.ext (by simpa [t,Nat.zero_add] using i.symm)
      simpa only [id] using h
    · intro a
      exact ⟨t,by simp [t],a⟩
  rw [exactlyAt]
  simp only [List.get_eq_getElem]
  change e.val.2∈r.cells[e.val.1.val]'(t.isLt) ↔ _
  rw [actual_filter,Finset.mem_filter]
  have present : e.val.2∈NativeBucket.Width.Menu.rowScope m.a.q e.val.1 :=
    (NativeIncidenceEnvelope.scope_mem ..).mpr e.property
  exact and_iff_right present

theorem original_occurrence (m : Mode) (c : BlockPos m) :
    ∃ e : Incidence m.a.q,(e.val.1.val,e.val.2)=rawAt m c := by
  obtain ⟨i,eq,hit⟩ := (listFrom_edges_iff _ 0 _).mp (rawAt_mem m c)
  let r := (sAt m.a m.d c.1).b
  let j : Fin m.a.q.rows.length := Fin.cast (cells_length r) i
  have z := (cell_membership r j (rawAt m c).2).mp hit
  refine ⟨⟨⟨j,(rawAt m c).2⟩,z.2.2⟩,?_⟩
  apply Prod.ext
  · simpa [j] using eq.symm
  · rfl

def occurrence (m : Mode) (c : BlockPos m) := Classical.choose (original_occurrence m c)

theorem occurrence_exact (m : Mode) (c : BlockPos m) :
    ((occurrence m c).val.1.val,(occurrence m c).val.2)=rawAt m c :=
  Classical.choose_spec (original_occurrence m c)

theorem occurrence_block (m : Mode) (c : BlockPos m) :
    (leftOwner m.a (occurrence m c).val.1,rightOwner m.a (occurrence m c).val.2)=c.1 := by
  apply (ordered_iff_own m c.1 (occurrence m c)).mp
  rw [occurrence_exact]
  exact rawAt_mem m c

/-- The actual concatenated mode bucket ranks enumerate true source
incidences without duplicates and without losing any incidence. -/
def originalIncidenceEquiv (m : Mode) : BlockPos m ≃ Incidence m.a.q :=
  Equiv.ofBijective (occurrence m) (by
    constructor
    · intro a b h
      have q : a.1=b.1 := (occurrence_block m a).symm.trans
        ((congrArg (fun e : Incidence m.a.q=>(leftOwner m.a e.val.1,rightOwner m.a e.val.2)) h).trans
          (occurrence_block m b))
      rcases a with ⟨x,u⟩
      rcases b with ⟨y,v⟩
      dsimp only at q
      subst y
      have raw : rawAt m ⟨x,u⟩=rawAt m ⟨x,v⟩ :=
        (occurrence_exact m ⟨x,u⟩).symm.trans
          ((congrArg (fun e : Incidence m.a.q=>(e.val.1.val,e.val.2)) h).trans
            (occurrence_exact m ⟨x,v⟩))
      have nd := listFrom_nodup (sAt m.a m.d x).b.cells 0
      have t := (List.nodup_iff_injective_get.mp nd) raw
      have vals := congrArg (@Fin.val _) t
      have uv : u=v := Fin.ext vals
      subst v
      rfl
    · intro e
      let q := (leftOwner m.a e.val.1,rightOwner m.a e.val.2)
      have h := (ordered_iff_own m q e).mpr rfl
      obtain ⟨i,eq⟩ := List.mem_iff_get.mp h
      let p : BlockPos m := ⟨q,Fin.cast (ordered_count _) i⟩
      have exact_ : rawAt m p=(e.val.1.val,e.val.2) := eq
      refine ⟨p,?_⟩
      apply Subtype.ext
      have E := (occurrence_exact m p).trans exact_
      have E1 := congrArg Prod.fst E
      have E2 := congrArg Prod.snd E
      exact Prod.ext (Fin.ext E1) E2)

#print axioms ordered_iff_own
#print axioms original_occurrence
#print axioms originalIncidenceEquiv
end SharpETH.Compact.NativeSourceCount

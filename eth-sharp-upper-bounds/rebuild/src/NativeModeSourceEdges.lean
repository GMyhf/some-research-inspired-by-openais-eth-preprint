import NativeBucketMeaning
import NativeDescriptorRightMeaning

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket
open NativeDescriptorMonomials (endpoint_origin)

theorem emitted_edge {n : Nat} (rs : List (Finset (Fin n))) (i : Fin rs.length)
    (base : Nat) (v : Fin n) (h : v∈rs.get i) :
    (base+i.val,v)∈listFrom base rs := by
  induction rs generalizing base with
  | nil => exact i.elim0
  | cons S rs ih =>
    refine Fin.cases (fun z=>?_) (fun j z=>?_) i h
    · unfold listFrom
      apply List.mem_append_left
      apply List.mem_map.mpr
      refine ⟨v,?_,by simp⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true z⟩
    · unfold listFrom
      apply List.mem_append_right
      have q := ih j (base+1) z
      simpa only [Fin.val_succ,Nat.add_assoc,Nat.add_comm 1] using q

theorem listFrom_edges_iff {n : Nat} (rs : List (Finset (Fin n))) (base : Nat)
    (e : Nat×Fin n) :
    e∈listFrom base rs ↔ ∃ i : Fin rs.length,e.1=base+i.val ∧ e.2∈rs.get i := by
  constructor
  · exact endpoint_origin rs base e
  · rintro ⟨i,hi,hv⟩
    obtain ⟨j,v⟩ := e
    change j=base+i.val at hi
    subst j
    exact emitted_edge rs i base v hv

theorem listFrom_nodup {n : Nat} (rs : List (Finset (Fin n))) (base : Nat) :
    (listFrom base rs).Nodup := by
  induction rs generalizing base with
  | nil => exact List.nodup_nil
  | cons S rs ih =>
    unfold listFrom
    rw [List.nodup_append]
    have nd : (((List.finRange n).filter fun v=>decide (v∈S)).map (fun v=>(base,v))).Nodup :=
      ((List.nodup_finRange _).filter _).map (fun _ _ e=>congrArg Prod.snd e)
    refine ⟨nd,ih (base+1),?_⟩
    intro e mem f later eq
    subst f
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,r,_⟩ := (listFrom_edges_iff rs (base+1) (base,v)).mp later
    change base=(base+1)+i.val at r
    omega

theorem ordered_source (a : Job) (i : Fin a.q.rows.length) (v : Fin a.q.n) :
    (i.val,v)∈a.ordered ↔
      i∈a.rowsBlock.set ∧ v∈a.varsBlock.set ∧ ∃ t∈a.q.rows[i.val]'i.isLt, v∈t := by
  unfold Job.ordered
  rw [listFrom_edges_iff]
  have len := cells_length a
  constructor
  · rintro ⟨u,hu,hv⟩
    have id_ : i.val=u.val := by simpa using hu
    apply (cell_membership a i v).mp
    simpa only [List.get_eq_getElem,id_] using hv
  · intro s
    let u : Fin a.cells.length := Fin.cast len.symm i
    refine ⟨u,by simp [u],?_⟩
    exact (cell_membership a i v).mpr s

#print axioms emitted_edge
#print axioms listFrom_edges_iff
#print axioms listFrom_nodup
#print axioms ordered_source
end SharpETH.Compact.NativeBucket

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! One binary elimination step in an explicitly filtered finite abelian
group. Removing one pivot and retaining its double computes the exact
intersection with the next kernel, even when addition has carries. -/

namespace Paper7.BinaryElimination

variable {G:Type*} [AddCommGroup G]

def generated (v:List G) := AddSubgroup.closure {x | x∈v}

theorem generated_le (v:List G) (A:AddSubgroup G) : generated v≤A ↔ ∀x∈v,x∈A :=
  ⟨fun h _ hx=>(A.closure_le.mp h) hx,fun h=>A.closure_le.mpr (fun x hx=>h x hx)⟩

theorem in_generated {v:List G} {x:G} (h:x∈v) : x∈generated v := AddSubgroup.subset_closure h

structure Level (K H:AddSubgroup G) where
  bit : G→ZMod 2
  zero : bit 0=0
  add : ∀x∈K,∀y∈K,bit (x+y)=bit x+bit y
  kernel : ∀x,x∈H ↔ x∈K ∧ bit x=0

namespace Level

variable {K H:AddSubgroup G} (d:Level K H)

include d in
theorem lower_le : H≤K := fun x hx=>((d.kernel x).mp hx).1

theorem sub {x y:G} (hx:x∈K) (hy:y∈K) : d.bit (x-y)=d.bit x-d.bit y := by
  have h:=d.add (x-y) (K.sub_mem hx hy) y hy
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

def pivot : List G→G
  | []=>0
  | x::xs=>if d.bit x=0 then pivot xs else x

theorem pivot_spec (v:List G) :
    (d.pivot v=0 ∧ ∀x∈v,d.bit x=0) ∨ (d.pivot v∈v ∧ d.bit (d.pivot v)≠0) := by
  induction v with
  | nil => exact Or.inl ⟨rfl,by simp⟩
  | cons x xs ih =>
    by_cases h:d.bit x=0
    · rw [pivot,if_pos h]
      rcases ih with ⟨h0,he⟩|⟨hm,hn⟩
      · exact Or.inl ⟨h0,fun z hz=>by rcases List.mem_cons.mp hz with rfl|hz;exact h;exact he _ hz⟩
      · exact Or.inr ⟨List.mem_cons_of_mem _ hm,hn⟩
    · rw [pivot,if_neg h];exact Or.inr ⟨List.mem_cons_self,h⟩

def adjust (p x:G) := if d.bit x=0 then x else x-p

def residual (v:List G) : List G := let p:=d.pivot v; (p+p)::v.map (d.adjust p)

private theorem nonzero_binary (b:ZMod 2) (hb:b≠0) : b=1 := by
  fin_cases b <;> first | rfl | exact (hb rfl).elim

private theorem twice_binary (b:ZMod 2) : b+b=0 := by fin_cases b <;> decide

private def doubleCoset (M:AddSubgroup G) (p:G) (hp:p+p∈M) : AddSubgroup G where
  carrier:={x|x∈M ∨ x-p∈M}
  zero_mem':=Or.inl M.zero_mem
  add_mem':=by
    intro x y hx hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact Or.inl (M.add_mem hx hy)
    · exact Or.inr (by convert M.add_mem hx hy using 1; abel)
    · exact Or.inr (by convert M.add_mem hx hy using 1; abel)
    · exact Or.inl (by convert M.add_mem (M.add_mem hx hy) hp using 1; abel)
  neg_mem':=by
    intro x hx
    rcases hx with hx|hx
    · exact Or.inl (M.neg_mem hx)
    · exact Or.inr (by convert M.sub_mem (M.neg_mem hx) hp using 1; abel)

private theorem pivot_mem (v:List G) : d.pivot v∈generated v := by
  rcases d.pivot_spec v with ⟨e,_⟩|⟨h,_⟩
  · rw [e];exact (generated v).zero_mem
  · exact in_generated h

private theorem residual_le_gen (v:List G) : generated (d.residual v)≤generated v := by
  apply (generated_le _ _).mpr
  intro z hz
  have hp:=d.pivot_mem v
  rcases List.mem_cons.mp hz with rfl|hz
  · exact (generated v).add_mem hp hp
  · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
    unfold adjust;split <;> first | exact in_generated hx | exact (generated v).sub_mem (in_generated hx) hp

theorem residual_lower (v:List G) (h:generated v≤K) : generated (d.residual v)≤H := by
  apply (generated_le _ _).mpr
  intro z hz
  have hp:=h (d.pivot_mem v)
  rcases List.mem_cons.mp hz with rfl|hz
  · exact (d.kernel _).mpr ⟨K.add_mem hp hp,(d.add _ hp _ hp).trans (twice_binary _)⟩
  · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
    have hk:=h (in_generated hx)
    by_cases e:d.bit x=0
    · rw [adjust,if_pos e];exact (d.kernel _).mpr ⟨hk,e⟩
    · rw [adjust,if_neg e]
      obtain ⟨_,hp1⟩:=(d.pivot_spec v).resolve_left (fun q=>e (q.2 x hx))
      exact (d.kernel _).mpr ⟨K.sub_mem hk hp,by rw [d.sub hk hp,nonzero_binary _ e,nonzero_binary _ hp1,sub_self]⟩

private theorem residual_cosets (v:List G) (x:G) :
    x∈generated v ↔ x∈generated (d.residual v) ∨ x-d.pivot v∈generated (d.residual v) := by
  let M:=generated (d.residual v)
  let p:=d.pivot v
  have hp2:p+p∈M := in_generated List.mem_cons_self
  let A:=doubleCoset M p hp2
  have hgen:generated v≤A := by
    apply (generated_le v A).mpr
    intro z hz
    have hm : d.adjust p z∈M := in_generated (List.mem_cons_of_mem _ (List.mem_map_of_mem hz))
    by_cases e:d.bit z=0
    · exact Or.inl (by simpa only [adjust,if_pos e] using hm)
    · exact Or.inr (by simpa only [adjust,if_neg e] using hm)
  refine ⟨fun h=>hgen h,?_⟩
  rintro (h|h)
  · exact d.residual_le_gen v h
  · have h':=(generated v).add_mem (d.residual_le_gen v h) (d.pivot_mem v)
    simpa only [sub_add_cancel] using h'

theorem intersection (v:List G) (h:generated v≤K) : generated (d.residual v)=generated v⊓H := by
  refine le_antisymm (le_inf (d.residual_le_gen v) (d.residual_lower v h)) ?_
  rintro x ⟨hx,hH⟩
  rcases (d.residual_cosets v x).mp hx with hx|hx
  · exact hx
  · rcases d.pivot_spec v with ⟨e,_⟩|⟨_,hp⟩
    · simpa only [e,sub_zero] using hx
    · have hpin : d.pivot v∈H := by
        convert H.sub_mem hH (d.residual_lower v h hx) using 1; abel
      exact (hp (((d.kernel _).mp hpin).2)).elim

theorem membership (v:List G) (h:generated v≤K) (x:G) (hx:x∈K) :
    x∈generated v ↔
      if d.bit x=0 then x∈generated (d.residual v)
      else d.bit (d.pivot v)≠0 ∧ x-d.pivot v∈generated (d.residual v) := by
  by_cases he:d.bit x=0
  · rw [if_pos he,d.intersection v h]
    exact ⟨fun h'=>⟨h',(d.kernel _).mpr ⟨hx,he⟩⟩,fun h'=>h'.1⟩
  · rw [if_neg he,d.residual_cosets]
    have hbad : x∉generated (d.residual v) := fun h'=>he (((d.kernel _).mp (d.residual_lower v h h')).2)
    rw [or_iff_right hbad]
    refine ⟨fun hm=>⟨?_,hm⟩,fun hm=>hm.2⟩
    rcases d.pivot_spec v with ⟨e,_⟩|⟨_,hn⟩
    · rw [e,sub_zero] at hm;exact (hbad hm).elim
    · exact hn

theorem adjust_lower (v:List G) (h:generated v≤K) (x:G) (hx:x∈K)
    (hp:d.bit x=0 ∨ d.bit (d.pivot v)≠0) : d.adjust (d.pivot v) x∈H := by
  by_cases he:d.bit x=0
  · rw [adjust,if_pos he];exact (d.kernel _).mpr ⟨hx,he⟩
  · have hk:=h (d.pivot_mem v)
    rw [adjust,if_neg he]
    exact (d.kernel _).mpr ⟨K.sub_mem hx hk,by rw [d.sub hx hk,nonzero_binary _ he,
      nonzero_binary _ (hp.resolve_left he),sub_self]⟩

theorem span_pivot_residual (v:List G) : generated (d.pivot v::d.residual v)=generated v := by
  apply le_antisymm
  · apply (generated_le _ _).mpr
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact d.pivot_mem v
    · exact d.residual_le_gen v (in_generated hx)
  · intro x hx
    let A:=generated (d.pivot v::d.residual v)
    have hl : generated (d.residual v)≤A := (generated_le _ _).mpr (fun _ hz=>in_generated (List.mem_cons_of_mem _ hz))
    rcases (d.residual_cosets v x).mp hx with hx|hx
    · exact hl hx
    · simpa only [sub_add_cancel] using A.add_mem (hl hx) (in_generated List.mem_cons_self)

end Level
end Paper7.BinaryElimination

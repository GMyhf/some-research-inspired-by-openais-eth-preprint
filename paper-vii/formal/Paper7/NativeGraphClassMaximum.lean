import Paper7.NativeGraphClassTable

/-! Determine the largest real class load by scanning the terminal
column of every class. The entire search range is the actual edge
count, and zero-size classes and the zero maximum are handled. -/
namespace Paper7.NativeGraphTable
open NativePhysicalSlots.Packing NativeGraphCounter NativeGraphProgram
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation PermissionBarePhysicalField NativePhysicalSlots

def ordCell (b n classId row col:Term k):Term k:=cell_ (block b n classId) n row col
theorem ordinal_value (b n c i j:Term k) (v:Fin k→ℕ):(ordCell b n c i j).eval v=cell (slot (b.eval v) (n.eval v) (c.eval v)) (n.eval v) (i.eval v) (j.eval v):=by
  rw [ordCell,NativeGraphCounter.position,at_block]
theorem accessible (b n D c j r:ℕ) (cl:c<D) (row:j≤n) (cap:r≤n):cell (slot b n c) n j r<slot b n D:=by
  have fits:=prefix_inside (slot b n c) n j r row cap
  have q:=Nat.mul_le_mul_left (width n) cl;rw [Nat.mul_succ] at q;unfold NativeGraphCounter.slot at *;omega

def loadAt (b n c q:Term k):Rel k:=.read (ordCell b n c n q)
theorem at_load (b n c q:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (tag:Fin E→Class a)
    (table_:Prefix (b.eval v) E (classes a) (fun j=>PermissionExposedCompactRank.rank (marks tag j)) m)
    (room:slot (b.eval v) E (classes a)≤C) (size:n.eval v=E) (cell:Class a) (ci:c.eval v=(number a cell).val) (small:q.eval v≤E):
    (loadAt b n c q).holds v m C↔q.eval v=load tag cell:=by
  change _<C∧m _=true↔_;rw [ordinal_value,size,ci]
  have addr:=accessible (b.eval v) E (classes a) (number a cell).val E (q.eval v) (number a cell).isLt le_rfl small
  rw [and_iff_right (addr.trans_le room),table_ _ (number a cell).isLt _ le_rfl _ small,decide_eq_true_eq]
  change _=PermissionExposedCompactRank.rank (marks tag (number a cell).val) E↔_;rw [original_marks]

def witness (b n D q:Term k):Rel k:=.ex D (loadAt b.up n.up index q.up)
def larger (b n D q:Term k):Rel k:=
  .ex D (.ex (n.up.plus (.constant 1)) (.and (.pure_ (less q.up.up index)) (loadAt b.up.up n.up.up index.up index)))

theorem maximum_ (tag:Fin E→Class a):∃c:Class a,load tag c=peak tag:=by
  let f:=fun i:Fin (classes a)=>load tag ((number a).symm i)
  have cap:0<classes a:=by unfold classes W;positivity
  have ne:(Finset.univ:Finset (Fin (classes a))).Nonempty:=⟨⟨0,cap⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,same⟩:=Finset.exists_mem_eq_sup' ne f
  refine ⟨(number a).symm i,?_⟩
  exact same.symm.trans (Finset.sup'_eq_sup ne f)
theorem peak_bound (tag:Fin E→Class a):peak tag≤E:=Finset.sup_le (fun _ _=>NativePhysicalSlots.count _)

theorem observed (b n D q:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (tag:Fin E→Class a)
    (table_:Prefix (b.eval v) E (classes a) (fun j=>PermissionExposedCompactRank.rank (marks tag j)) m)
    (room:slot (b.eval v) E (classes a)≤C) (size:n.eval v=E) (cells:D.eval v=classes a) (small:q.eval v≤E):
    (witness b n D q).holds v m C↔∃c:Class a,q.eval v=load tag c:=by
  have one (s:Fin (classes a)):
      (loadAt b.up n.up index q.up).holds (extend v s.val) m C↔q.eval v=load tag ((number a).symm s):=by
    have h:=at_load b.up n.up index q.up (extend v s.val) m C tag
    simp only [Term.lifted,index_value] at h;exact h table_ room size _ (by rw [Equiv.apply_symm_apply]) small
  change (∃i<D.eval v,_)↔_;rw [cells];constructor
  · rintro ⟨i,hi,h⟩;exact ⟨_,(one ⟨i,hi⟩).mp h⟩
  · rintro ⟨c,eq⟩;exact ⟨_,(number a c).isLt,(one _).mpr (by rwa [Equiv.symm_apply_apply])⟩

theorem above (b n D q:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (tag:Fin E→Class a)
    (table_:Prefix (b.eval v) E (classes a) (fun j=>PermissionExposedCompactRank.rank (marks tag j)) m)
    (room:slot (b.eval v) E (classes a)≤C) (size:n.eval v=E) (cells:D.eval v=classes a):
    (larger b n D q).holds v m C↔∃c:Class a,q.eval v<load tag c:=by
  have one (s:Fin (classes a)) (j:ℕ) (lo:j≤E):
      ((Rel.pure_ (less q.up.up index)).and (loadAt b.up.up n.up.up index.up index)).holds
        (extend (extend v s.val) j) m C↔q.eval v<j ∧ j=load tag ((number a).symm s):=by
    have h:=at_load b.up.up n.up.up index.up index (extend (extend v s.val) j) m C tag
    simp only [Term.lifted,index_value] at h
    simp only [Rel.holds,less_,Term.lifted,index_value,h table_ room size ((number a).symm s) (by rw [Equiv.apply_symm_apply]) lo]
  change (∃c<D.eval v,∃j<n.up.eval (extend v c)+1,_)↔_;simp only [Term.lifted,size,cells]
  constructor
  · rintro ⟨c,hc,j,hj,h⟩;obtain ⟨lt,eq⟩:=(one ⟨c,hc⟩ j (by omega)).mp h;exact ⟨_,lt.trans_eq eq⟩
  · rintro ⟨c,lt⟩;have le_:load tag c≤E:=NativePhysicalSlots.count _
    exact ⟨_,(number a c).isLt,load tag c,Nat.lt_succ_of_le le_,(one (number a c) _ le_).mpr ⟨lt,by rw [Equiv.symm_apply_apply]⟩⟩

def maximumField (b n D:Term k):Field k:=⟨n.plus (.constant 1),
  .and (.pure_ (less index (n.up.plus (.constant 1)))) (.and (witness b.up n.up D.up index) (.not (larger b.up n.up D.up index)))⟩

theorem maximum_read (b n D:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (tag:Fin E→Class a)
    (table_:Prefix (b.eval v) E (classes a) (fun j=>PermissionExposedCompactRank.rank (marks tag j)) m)
    (room:slot (b.eval v) E (classes a)≤C) (size:n.eval v=E) (cells:D.eval v=classes a):
    Exact (maximumField b n D) v m C (peak tag):=by
  constructor
  · change peak tag<n.eval v+1;rw [size];exact Nat.lt_succ_of_le (peak_bound _)
  · intro j;let z:=extend v j
    have hit:=observed b.up n.up D.up index z m C tag
    have big:=above b.up n.up D.up index z m C tag
    simp only [z,Term.lifted,index_value] at hit big
    simp only [maximumField,Rel.holds,less_,Term.lifted,index_value,Term.plus,Term.eval,Bin.eval,size]
    by_cases fj:j≤E
    · rw [and_iff_right (Nat.lt_succ_of_le fj),hit table_ room size cells fj,big table_ room size cells]
      have all_ (c:Class a):load tag c≤peak tag:=by
        have h:=Finset.le_sup (f:=fun s:Fin (classes a)=>load tag ((number a).symm s)) (Finset.mem_univ ((number a) c))
        change load tag ((number a).symm ((number a) c))≤peak tag at h
        rwa [Equiv.symm_apply_apply] at h
      obtain ⟨p,eq⟩:=maximum_ tag
      constructor
      · rintro ⟨⟨c,hc⟩,no⟩;apply Nat.le_antisymm (hc ▸ all_ c);by_contra! lo;exact no ⟨p,eq ▸ lo⟩
      · rintro rfl;exact ⟨⟨p,eq.symm⟩,fun ⟨c,lt⟩=>(all_ c).not_gt lt⟩
    · exact iff_of_false (fun h=>fj (Nat.le_of_lt_succ h.1)) (fun eq=>fj (eq ▸ peak_bound _))

end Paper7.NativeGraphTable
#print axioms Paper7.NativeGraphTable.maximum_read

import Paper7.NativeGraphScoreSweep

/-! The same chronological score sweeps also retain every intermediate
count. For a packet class the bit at (edge,rank) is therefore the rank
of that edge among all earlier inputs of that exact class. -/
namespace Paper7.NativeGraphCounter
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open PermissionBareRecordRelation PermissionBarePrefixMachine PermissionExposedShiftMachine PermissionExposedCompactRank
attribute [local instance] Classical.propDecidable

def cell (b n i j:ℕ):ℕ:=spot (b+n+1+(n+1)) (n+1) i j
def cell_ (b n i j:Term k):Term k:=cellT (gridA b n) (wide n) i j
theorem position (b n i j:Term k) (v:Fin k→ℕ):(cell_ b n i j).eval v=cell (b.eval v) (n.eval v) (i.eval v) (j.eval v):=located ..

theorem prefix_inside (b n i j:ℕ) (row:i≤n) (col:j≤n):cell b n i j<b+width n:=by
  have h:=Cuboid.inside (b+n+1+(n+1)) (n+1) 1 (n+1) i 0 j (Nat.lt_succ_of_le row) (by decide) (Nat.lt_succ_of_le col)
  rw [Nat.one_mul] at h;unfold cell spot width;omega

def Prefix (base n bound:ℕ) (tally:ℕ→ℕ→ℕ) (m:ℤ→Bool):Prop:=
  ∀c<bound,∀i≤n,∀j≤n,m (cell (slot base n c) n i j)=decide (j=tally c i)

theorem prefix_counted (n b src:Term k) (p:Rel (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool) (safe:src.eval v≤b.eval v):
    let flags:=fun i=>decide (p.holds (extend v i) m (src.eval v))
    let out:=rows 0 m ((count n b src p).rows v)
    agree (b.eval v) out m ∧ ∀i≤n.eval v,∀j≤n.eval v,out (cell (b.eval v) (n.eval v) i j)=decide (j=rank flags i):=by
  let flags:=fun i=>decide (p.holds (extend v i) m (src.eval v))
  let mid:=rows 0 m ((fill n b src p).rows v)
  obtain ⟨save,flags_⟩:=filled n b src p v m safe
  obtain ⟨old,yes⟩:=generated b n v mid flags flags_
  dsimp only
  simp only [count,Family.rows,rows_append]
  exact ⟨fun i hi=>(old _ (hi.trans_le (Nat.le_add_right ..))).trans (save _ hi),yes⟩

theorem all_prefix (words n b src:Term k) (p:Rel (k+2)) (v:Fin k→ℕ) (m:ℤ→Bool) (safe:src.eval v≤b.eval v):
    let f:=fun c=>rank (observes p v m (src.eval v) c)
    let out:=rows 0 m ((sweep words n b src p).rows v)
    agree (b.eval v) out m ∧ Prefix (b.eval v) (n.eval v) (words.eval v) f out:=by
  let B:=b.eval v;let N:=n.eval v;let S:=src.eval v
  let f:=fun c=>rank (observes p v m S c)
  let P:=fun j s=>agree B s m ∧ Prefix B N j f s
  apply folded _ words v m P ⟨fun _ _=>rfl,fun c h=>False.elim (Nat.not_lt_zero c h)⟩
  intro j _ s prior
  let z:=extend v j;let b':=block b.up n.up index
  have bv:b'.eval z=slot B N j:=by rw [at_block,Term.lifted,Term.lifted,index_value]
  have le_:B≤slot B N j:=Nat.le_add_right ..
  obtain ⟨old,yes⟩:=prefix_counted n.up b' src.up p z s (by rw [Term.lifted,bv];exact safe.trans le_)
  have same (i:ℕ):p.holds (extend z i) s (src.up.eval z)↔p.holds (extend z i) m S:=by
    rw [Term.lifted];have fr:=PermissionExposedResponseRows.freeze p src.up.up (extend (extend v j) i) m s
    simp only [Term.lifted] at fr;exact fr (fun u hu=>prior.1 u (hu.trans_le safe))
  have flags:(fun i=>decide (p.holds (extend z i) s (src.up.eval z)))=observes p v m S j:=by
    funext i;apply Bool.eq_iff_iff.mpr;simpa only [observes,decide_eq_true_eq] using same i
  rw [flags,Term.lifted,bv] at yes;rw [bv] at old
  refine ⟨fun i hi=>(old _ (hi.trans_le le_)).trans (prior.1 _ hi),?_⟩
  intro c h i row r col
  rcases Nat.lt_succ_iff_lt_or_eq.mp h with lt|rfl
  · have fit:=prefix_inside (slot B N c) N i r row col
    have before:slot B N c+width N≤slot B N j:=by
      have q:=Nat.mul_le_mul_left (width N) lt;rw [Nat.mul_succ] at q;unfold slot;omega
    exact (old _ (fit.trans_le before)).trans (prior.2 c lt i row r col)
  · exact yes i row r col

end Paper7.NativeGraphCounter
#print axioms Paper7.NativeGraphCounter.all_prefix

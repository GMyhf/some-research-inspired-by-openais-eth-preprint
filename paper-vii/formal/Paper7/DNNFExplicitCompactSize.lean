import Paper7.DNNFExplicitCompactFields

/-! Explicit bit counts charge every coordinate, opcode and relative
operand in every occurrence, as well as the separate row-count field. -/
namespace Paper7.DNNF.Explicit.CompactFile
open BitStream

theorem point_range (N x y : ℕ) (hx:x<N) (hy:y<N) (e : Printed.Edge) (h:e∈Printed.atPoint N x y):
    e.1.1<N ∧ e.1.2<N ∧ e.2.1<N ∧ e.2.2<N:=by
  have pos:0<N:=by omega
  have a:=Nat.mod_lt (x+1) pos;have b:=Nat.mod_lt (y+1) pos;have c:=Nat.mod_lt (x+y) pos
  unfold Printed.atPoint at h
  simp only [List.mem_append] at h
  rcases h with h|h|h|h
  all_goals split at h
  all_goals first | exact False.elim (List.not_mem_nil h) |
    (obtain rfl:=List.mem_singleton.mp h;exact ⟨hx,hy,by assumption,by assumption⟩)

theorem ranges (N : ℕ) (e : Printed.Edge) (h:e∈Printed.entries N):
    e.1.1<N ∧ e.1.2<N ∧ e.2.1<N ∧ e.2.2<N:=by
  obtain ⟨x,hx,y,hy,H⟩:∃x<N,∃y<N,e∈Printed.atPoint N x y:=by
    simpa only [Printed.entries,List.mem_flatMap,List.mem_range] using h
  exact point_range N x y hx hy e H
def wordBound (limit : ℕ):=2*addressWidth (limit+1)+1
theorem field_bound (x L : ℕ) (h:x≤L):(header.bits x).length≤wordBound L:=by
  rw [Codec.bit_length];change 2*addressWidth (x+1)+1≤2*addressWidth (L+1)+1
  have w:=width_mono (Nat.add_le_add_right h 1);omega
theorem body_bound (C : Codec X) (xs : List X) (L : ℕ) (h:∀x∈xs,(C.bits x).length≤L):
    (encode C xs).length≤wordBound xs.length+L*xs.length:=by
  rw [encode,List.length_append]
  exact Nat.add_le_add (field_bound _ _ le_rfl) (Printed.flat_length _ _ _ h)

theorem edge_size (N : ℕ):
    (encode edge (Printed.entries N)).length≤wordBound ((Printed.entries N).length)+4*wordBound N*(Printed.entries N).length:=by
  apply body_bound
  intro e h;obtain ⟨a,b,c,d⟩:=ranges N e h
  rw [edge_bits]
  simp only [List.length_append]
  have h1:=field_bound _ _ a.le;have h2:=field_bound _ _ b.le
  have h3:=field_bound _ _ c.le;have h4:=field_bound _ _ d.le
  exact (Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 h4))).trans (le_of_eq (by ring))

theorem row_bound (N : ℕ) (r : CircuitFile.Record)
    (h:r∈CircuitFile.rows (Printed.entries N)):r.tag≤N+5 ∧ r.first≤N+5 ∧ r.second≤N+5:=by
  simp only [CircuitFile.rows,List.mem_cons,List.mem_flatMap] at h
  rcases h with rfl|⟨e,he,h⟩
  · change 2≤N+5 ∧ 1≤N+5 ∧ 0≤N+5;omega
  · obtain ⟨a,b,c,d⟩:=ranges N e he
    simp only [CircuitFile.edgeRecords,CircuitFile.tail,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>dsimp only <;>omega

theorem circuit_size (N : ℕ):let rs:=CircuitFile.rows (Printed.entries N)
    (encode row rs).length≤wordBound rs.length+3*wordBound (N+5)*rs.length:=by
  apply body_bound
  intro r h;obtain ⟨a,b,c⟩:=row_bound N r h
  rw [row_bits]
  simp only [List.length_append]
  have aa:=field_bound _ _ a;have bb:=field_bound _ _ b;have cc:=field_bound _ _ c
  omega

end Paper7.DNNF.Explicit.CompactFile
#print axioms Paper7.DNNF.Explicit.CompactFile.edge_size
#print axioms Paper7.DNNF.Explicit.CompactFile.circuit_size

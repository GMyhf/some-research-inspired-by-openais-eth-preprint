import Paper7.NativeGraphPhysicalPlacement
import Paper7.NativeDfsChildNames

/-! Test the selected group on a genuine vertex, or on either endpoint
of a genuine parent edge, by reading the graph-only chooser's RAM.
This includes isolated vertices, for which no incident edge can be
used as a substitute for the original winning word. -/
namespace Paper7.NativeDfsNetwork.Scan
open NativeGraphTable NativeGraphProgram NativeGraphLabels NativeGraphTrial
  NativePhysicalSlots.Packing NativePhysicalSlots.File NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation PermissionBarePhysicalField

def vertexWord (P:Ports k) (vertexId:Term k):Field k:=
  ⟨P.dims 3,present (up P.dims) vertexId.up index⟩

theorem vertex_read (P:Ports k) (id:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin B) (ready:Ready P v m cap a x y) (hi:id.eval v<V+B):
    Exact (vertexWord P id) v m cap (history x y a (id.eval v)):=by
  let h:=history x y a (id.eval v)
  have fit:h<W a:=history_fits x y _
  obtain ⟨ed,_,_,ws⟩:=ready.sizes_
  refine ⟨ws ▸ fit,?_⟩;intro j;let z:=extend v j
  have sizes_:=(sizes (up P.dims) z)
  simp only [z,up,Term.lifted] at sizes_
  rw [ed,ws] at sizes_
  have addr:(vertexT ((up P.dims) 5) (stride (up P.dims)) (offset (up P.dims)) id.up index).eval z=
      vertex ((P.dims 5).eval v) (str (tests E a) (W a)) (off (tests E a) (W a)) (id.eval v) j:=by
    rw [located,sizes_.2,sizes_.1];simp only [up,z,Term.lifted,index_value];rfl
  change (present (up P.dims) id.up index).holds z m cap↔j=h
  simp only [present,Rel.holds,less_]
  rw [addr]
  simp only [z,up,index_value,Term.lifted]
  change (j<(P.dims 3).eval v ∧ _ ∧ _)↔_
  rw [ws]
  by_cases lo:j<W a
  · obtain ⟨room,read_⟩:=ready.labels_ _ hi _ lo
    rw [and_iff_right lo,and_iff_right room,read_,decide_eq_true_eq];exact eq_comm
  · exact iff_of_false (fun eq=>lo eq.1) (fun e=>lo (e ▸ fit))

def extract (F:PermissionBarePhysicalField.Field k) (b u d:Term k):Field k:=
  (F.quot (powerField b u ((Term.constant 6).times d))).rem (input (.constant 64))
theorem extracted (F:PermissionBarePhysicalField.Field k) (b u d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ)
    (word_:Label a) (i:Fin a) (di:d.eval v=i.val) (value_:Exact F v m cap (finFunctionFinEquiv word_).val)
    (grid:Powers m (b.eval v) (u.eval v) cap) (fits:W a≤u.eval v):
    Exact (extract F b u d) v m cap (word_ i).val:=by
  let exp_:=(Term.constant 6).times d
  have e:exp_.eval v=6*i.val:=by rw [Term.times_value,di];rfl
  have power:2^exp_.eval v=64^i.val:=by rw [e,pow_mul];rfl
  have small:64^i.val≤u.eval v:=(Nat.pow_le_pow_right (by decide:0<64) i.isLt.le).trans fits
  have ee:exp_.eval v≤u.eval v:=(Nat.lt_two_pow_self (n:=exp_.eval v)).le.trans (power ▸ small)
  have mask:Exact (powerField b u exp_) v m cap (64^i.val):=power ▸ power_read b u exp_ v m cap grid ee (power ▸ small)
  rw [←PermissionBareWordDigit.read_word word_ i]
  exact (value_.div mask (Nat.pow_pos (by decide))).mod (show Exact (input (.constant 64)) v m cap 64 from entered ..) (by decide)

noncomputable def groupWord {a:ℕ} (x:Fin E→Fin V) (y:Fin E→Fin B) (i:ℕ):Label a:=code a (history x y a i)
theorem group_left (x:Fin E→Fin V) (y:Fin E→Fin B) (v:Fin V):groupWord (a:=a) x y v.val=finalWord x y (.inl v):=by
  simp only [groupWord,finalWord,key_left,history]
theorem group_right (x:Fin E→Fin V) (y:Fin E→Fin B) (w:Fin B):groupWord (a:=a) x y (V+w.val)=finalWord x y (.inr w):=by
  simp only [groupWord,finalWord,key_right,history]

theorem vertex_group (P:Ports k) (id b u d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin B) (ready:Ready P v m cap a x y) (hi:id.eval v<V+B)
    (i:Fin a) (di:d.eval v=i.val) (grid:Powers m (b.eval v) (u.eval v) cap) (fits:W a≤u.eval v):
    Exact (extract (vertexWord P id) b u d) v m cap ((groupWord x y (id.eval v)) i).val:=by
  apply extracted _ _ _ _ _ _ _ _ _ di _ grid fits
  rw [groupWord,numeric_code _ (history_fits ..)];exact vertex_read P id v m cap x y ready hi

theorem edge_group (r:Bool) (P:Ports k) (edge b u d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin B) (ready:Ready P v m cap a x y) (j:Fin E) (ej:edge.eval v=j.val)
    (i:Fin a) (di:d.eval v=i.val) (grid:Powers m (b.eval v) (u.eval v) cap) (fits:W a≤u.eval v):
    Exact (extract (sideField r P edge) b u d) v m cap (((if r then (graphTag x y a j).2 else (graphTag x y a j).1) i).val):=
  extracted _ _ _ _ _ _ _ _ _ di (side_read r P edge v m cap x y ready j ej) grid fits

end Paper7.NativeDfsNetwork.Scan
#print axioms Paper7.NativeDfsNetwork.Scan.edge_group

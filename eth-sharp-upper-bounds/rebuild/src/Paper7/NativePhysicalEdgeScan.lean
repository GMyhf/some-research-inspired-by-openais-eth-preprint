import Paper7.NativePhysicalGraphBytes
import Paper7.NativePhysicalBinaryRead

/-! Read any real slot directly from the ordered binary graph records.
Parallel edges and the two Boolean port settings use their own physical
records; unoccupied slots fail the search. -/
namespace Paper7.NativePhysicalSlots.File
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open CircuitEncoding.Code
variable {a B E:ℕ}

inductive Which where | present | row | col deriving DecidableEq

def Which.enabled (c:Which) (Y X:Fin E→Bool) (e:Fin E):Bool:=match c with
  | .present=>true | .row=>Y e | .col=>X e

def Which.test (c:Which) (end_:Term k):Rel k:=match c with
  | .present=>.pure_ (.eq (.constant 0) (.constant 0))
  | .row=>.read end_ | .col=>.read (end_.plus (.constant 1))

def edgeStart (b wb wa e:Term k):Term k:=b.plus (((wb.plus wa).plus (.constant 2)).times e)
def edgeRead (kind:Which) (b u src wb wa e p x:Term k):Rel k:=
  let t:=edgeStart src wb wa e
  .and (numeral b u t wb p) (.and (numeral b u (t.plus wb) wa x) (kind.test ((t.plus wb).plus wa)))

def findEdge (kind:Which) (b u src wb wa n p x:Term k):Rel k:=
  .ex n (edgeRead kind b.up u.up src.up wb.up wa.up index p.up x.up)

theorem read_edge (c:Which) (b u src wb wa e p x:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (edges:Locations a B E) (Y X:Fin E→Bool) (j:Fin E) (P:Fin B) (i:Fin (2^a))
    (grid:Powers m (b.eval v) (u.eval v) C) (pw:wb.eval v=B.size) (sw:wa.eval v=a)
    (ej:e.eval v=j.val) (pi:p.eval v=P.val) (xi:x.eval v=i.val)
    (available:max (max B.size a) (max P.val i.val)≤u.eval v)
    (room:src.eval v+(geometry edges Y X).length≤C)
    (data:view m (src.eval v) (geometry edges Y X).length=geometry edges Y X):
    (edgeRead c b u src wb wa e p x).holds v m C↔edges j=(P,i) ∧ c.enabled Y X j=true:=by
  let s:=src.eval v;let U:=u.eval v;let t:=edgeStart src wb wa e;let pos:=s+edgeWidth a B*j.val
  have tv:t.eval v=pos:=by
    change src.eval v+(((wb.plus wa).plus (.constant 2)).times e).eval v=pos
    rw [Term.times_value];change s+(wb.eval v+wa.eval v+2)*e.eval v=pos;rw [pw,sw,ej];rfl
  have nxt:(t.plus wb).eval v=pos+B.size:=by change t.eval v+wb.eval v=_;rw [tv,pw]
  have end_:((t.plus wb).plus wa).eval v=pos+B.size+a:=by change (t.plus wb).eval v+wa.eval v=_;rw [nxt,sw]
  have fit₀:B<2^B.size:=Nat.size_le.mp le_rfl
  have real_:=edge_fields edges Y X m s data j
  have cap:pos+edgeWidth a B≤C:=by
    have h:edgeWidth a B*(j.val+1)≤edgeWidth a B*E:=Nat.mul_le_mul_left _ j.isLt
    rw [Nat.mul_succ,Nat.mul_comm (edgeWidth a B) E] at h
    rw [graph_length] at room;change s+E*edgeWidth a B≤C at room;unfold pos;omega
  have cap':pos+B.size+a+2≤C:=by simpa only [edgeWidth,Nat.add_assoc] using cap
  have bs:B.size≤U:=(le_max_left ..).trans ((le_max_left ..).trans available)
  have as_:a≤U:=(le_max_right ..).trans ((le_max_left ..).trans available)
  have ps:P.val≤U:=(le_max_left ..).trans ((le_max_right ..).trans available)
  have is_:i.val≤U:=(le_max_right ..).trans ((le_max_right ..).trans available)
  have first:=checked b u t wb p v m C (edges j).1.val grid (pw ▸ bs) (pi ▸ ps)
    (by rw [tv,pw];omega) (pw ▸ ((edges j).1.isLt.trans fit₀)) (by rw [pi,pw];exact P.isLt.trans fit₀)
    (by rw [tv,pw];exact real_.1)
  have last_:=checked b u (t.plus wb) wa x v m C (edges j).2.val grid (sw ▸ as_) (xi ▸ is_)
    (by rw [nxt,sw];omega) (sw ▸ (edges j).2.isLt) (by rw [xi,sw];exact i.isLt) (by rw [nxt,sw];exact real_.2.1)
  have flag:(c.test ((t.plus wb).plus wa)).holds v m C↔c.enabled Y X j=true:=by
    cases c with
    | present=>exact iff_of_true rfl rfl
    | row=>change (_<C ∧ m _=true)↔_;rw [end_,real_.2.2.1,and_iff_right (by omega)];rfl
    | col=>change ((t.plus wb).eval v+wa.eval v+1<C∧m ((t.plus wb).eval v+wa.eval v+1:ℕ)=true)↔_
           rw [nxt,sw,real_.2.2.2,and_iff_right (by omega)];rfl
  change ((numeral b u t wb p).holds v m C∧(numeral b u (t.plus wb) wa x).holds v m C∧_)↔_
  rw [first,last_,flag,pi,xi];simp only [Fin.val_inj,Prod.ext_iff];tauto

theorem finds (c:Which) (b u src wb wa n p x:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (edges:Locations a B E) (Y X:Fin E→Bool) (P:Fin B) (i:Fin (2^a))
    (grid:Powers m (b.eval v) (u.eval v) C) (pw:wb.eval v=B.size) (sw:wa.eval v=a) (ne:n.eval v=E)
    (pi:p.eval v=P.val) (xi:x.eval v=i.val) (available:max (max B.size a) (max P.val i.val)≤u.eval v)
    (room:src.eval v+(geometry edges Y X).length≤C) (data:view m (src.eval v) (geometry edges Y X).length=geometry edges Y X):
    (findEdge c b u src wb wa n p x).holds v m C↔∃j,edges j=(P,i) ∧ c.enabled Y X j=true:=by
  have body (j:Fin E):
      (edgeRead c b.up u.up src.up wb.up wa.up index p.up x.up).holds (extend v j.val) m C ↔ _:=
    read_edge c _ _ _ _ _ _ _ _ _ m C edges Y X j P i (by simpa only [Term.lifted] using grid)
      ((Term.lifted ..).trans pw) ((Term.lifted ..).trans sw) (index_value ..) ((Term.lifted ..).trans pi)
      ((Term.lifted ..).trans xi) (by simpa only [Term.lifted] using available) (by simpa only [Term.lifted] using room)
      (by simpa only [Term.lifted] using data)
  change (∃j<n.eval v,_)↔_;rw [ne];constructor
  · rintro ⟨i,hi,yes⟩;exact ⟨⟨i,hi⟩,(body ⟨i,hi⟩).mp yes⟩
  · rintro ⟨j,yes⟩;exact ⟨j.val,j.isLt,(body j).mpr yes⟩

end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.finds

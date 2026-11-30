import Paper7.NativeDfsChildHeader

noncomputable section
namespace Paper7.NativeDfsNetwork.Scan
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTable
open NativeGraphLabels NativeGraphMeasure NativeGraphTrial NativeGraphFrame NativeGraphCounter
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBarePhysicalField PermissionBareRecordRelation
open CircuitLanguages ReductionLanguages

def streams (P:Ports k) (b u d g top vw pw:Term k):Plan k:=
  .seq (part false P b u d g top vw pw) (part true P b u d g top vw pw)
def payload (P:Ports k) (b u d g top:Term k):Plan k:=
  sizeField b u (vertexCount P top) (sizeField b.up.up u.up.up (numPackets P.up.up)
    (streams P.up.up.up.up b.up.up.up.up u.up.up.up.up d.up.up.up.up g.up.up.up.up top.up.up.up.up index.up.up index))
def headerFields (P:Ports k) (top next:Term k):Fin 4→PermissionBarePhysicalField.Field k:=
  ![edgeCount P top,vertexCount P top,numPackets P,input next]
def sourceFile (P:Ports k) (b u d g top next:Term k):Plan k:=
  frame (by decide:4≤252) (fun j=>unaryField (by decide) j (headerFields P top next j)) (payload P b u d g top)

theorem payload_bytes (P:Ports k) (b u d g top:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin B) (D:Fin a) (G:Fin 64) (state:Counted P b u top v m C x y D G)
    (we:W a≤u.eval v) (er:E≤u.eval v) (old_:V+B<u.eval v) (pfit:packets (graphTag x y a)<u.eval v)
    (di:d.eval v=D.val) (gi:g.eval v=G.val):
    text_ (u.eval v) m C (payload P b u d g top) v=childBytes x y D G:=by
  let U:=u.eval v;let n:=childV (rowGroup x y D) (colGroup x y D) G;let p:=packets (graphTag x y a)
  let z:=extend (extend v n) n.size;let w:=extend (extend z p) p.size
  let final_:=streams P.up.up.up.up b.up.up.up.up u.up.up.up.up d.up.up.up.up g.up.up.up.up top.up.up.up.up index.up.up index
  let more:=sizeField b.up.up u.up.up (numPackets P.up.up) final_
  have small:n<U:=(Nat.add_le_add (NativePhysicalSlots.count _) (NativePhysicalSlots.count _)).trans_lt old_
  have pick:=size_field b u (vertexCount P top) more v m C n (child_counts P b u top v m C x y D G state).1 state.powers small
  have sz:Counted P.up.up b.up.up u.up.up top.up.up z m C x y D G:=(state.lifted n).lifted n.size
  have pk:=size_field b.up.up u.up.up (numPackets P.up.up) final_ z m C p
    (counts_ P.up.up z m C x y sz.ready).2.2 sz.powers
  simp only [z,Term.lifted] at pk
  apply pick.trans;apply (pk pfit).trans
  have endState:= (sz.lifted p).lifted p.size
  have both (r:Bool):text_ U m C (part r P.up.up.up.up b.up.up.up.up u.up.up.up.up d.up.up.up.up g.up.up.up.up top.up.up.up.up index.up.up index) w
      =(slots (mask x y D G r)).flatMap (sideBytes x y D G r):=by
    apply part_code x y D G r _ _ _ _ _ _ _ _ w m C U endState
    · simp only [w,z,Term.lifted];rfl
    · exact we
    · exact er
    · exact old_
    · exact pfit
    · simpa only [w,z,Term.lifted] using di
    · simpa only [w,z,Term.lifted] using gi
    · simp only [w,z,Term.lifted,index_value];rfl
    · simp only [w,index_value];rfl
  exact (congrArg₂ List.append (both false) (both true)).trans (rows_ordered x y D G)

theorem original_file (P:Ports k) (b u d g top next:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin B) (D:Fin a) (G:Fin 64) (state:Counted P b u top v m C x y D G)
    (we:W a≤u.eval v) (er:E+E<u.eval v) (old_:V+B<u.eval v) (pk:packets (graphTag x y a)<u.eval v)
    (di:d.eval v=D.val) (gi:g.eval v=G.val) (next_:next.eval v<u.eval v):
    let n:=childV (rowGroup x y D) (colGroup x y D) G;let e:=childE x y (rowGroup x y D) (colGroup x y D) G
    text_ (u.eval v) m C (sourceFile P b u d g top next) v=Fields.bits (RawFamily.binarySource (by decide:4≤252)
      (values e n (packets (graphTag x y a)) (next.eval v)) (childBytes x y D G)):=by
  let n:=childV (rowGroup x y D) (colGroup x y D) G;let e:=childE x y (rowGroup x y D) (colGroup x y D) G
  let f:=values e n (packets (graphTag x y a)) (next.eval v)
  let fields:=headerFields P top next;let U:=u.eval v
  obtain ⟨v_,e_⟩:=child_counts P b u top v m C x y D G state
  have val (j:Fin 4):Exact (fields j) v m C (f j):=by
    fin_cases j;exact e_;exact v_;exact (counts_ P v m C x y state.ready).2.2;exact entered .. 
  have fits (j:Fin 4):f j<U:=by
    fin_cases j
    · exact (Nat.add_le_add (NativePhysicalSlots.count _) (NativePhysicalSlots.count _)).trans_lt er
    · exact (Nat.add_le_add (NativePhysicalSlots.count _) (NativePhysicalSlots.count _)).trans_lt old_
    · exact pk
    · exact next_
  let hk:4≤252:=by decide
  let head:Fin 4→Plan k:=fun j=>unaryField hk j (fields j)
  have caps:=header_ hk head f v m C U (fun j=>unary_field hk j (fields j) U v m C (f j) (val j) (fits j)) 4 le_rfl
  let body:=payload P b u d g top
  have bits:=payload_bytes P b u d g top v m C x y D G state we ((Nat.le_add_right ..).trans er.le) old_ pk di gi
  change text_ U m C (header head 4 le_rfl) v++(text_ U m C (expand _ body) v++text_ U m C (atom hk .end_) v)=_
  rw [caps,expanded,atom,literal_,RawFamily.binarySource,exact_bytes,RawFamily.file]
  rw [show text_ U m C body v=childBytes x y D G from bits]
  simp only [List.flatMap_append,List.flatMap_map,List.flatMap_singleton,List.append_assoc];rfl
end Paper7.NativeDfsNetwork.Scan
#print axioms Paper7.NativeDfsNetwork.Scan.original_file

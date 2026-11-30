import Paper7.NativeDfsSweepVisit
import Paper7.NativeDfsFileArguments
/-! The address iterator can be suspended between child calls. Its
entire live state has a polynomially sized finite representation;
advancing that representation once recovers the next original prefix,
its stop and yield bits, and the actual addressed bytes on a yield. -/
noncomputable section
namespace Paper7.NativeDfsBudget.Masked.Runtime.Cursor
open Bank Hardware NativeDfsControl NativeGraphLabels NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat Public NativeBinary
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open PermissionExposedPairStream

structure Frame where
  E:ℕ
  ar:ℕ
  tag:Fin E→Class ar
  d:Fin ar
  n:ℕ
  m:ℕ

def Frame.values (f:Frame):Fin 5→ℕ:=env_ f.tag f.d f.n f.m
def Frame.width (f:Frame):ℕ:=baseT.eval f.values
def Frame.weights (f:Frame):List ℕ:=staticWeights f.tag f.d f.n
def Frame.slots (f:Frame) (i:ℕ):List Slot:=(stackStep f.weights)^[i] (pushRoot f.n f.m)
def Frame.full (f:Frame) (i:ℕ):ℤ→Bool:=store f.tag f.d f.n f.m i
def Frame.saved (f:Frame):ℕ→List Bool
  | 0=>[]
  | i+1=>view (f.full (i+1)) 0 f.width

def Frame.after (f:Frame) (i:ℕ):ℤ→Bool:=rows 0 (NativeBinary.memory (f.saved i)) (program.rows f.values)
def Frame.issue (f:Frame):ℕ:=(Micro.one D).eval f.values
def Frame.bytes (f:Frame) (i:ℕ):List Bool:=
  let m:=rows 0 (f.after i) (grid.rows f.values)
  text_ (boundT.eval f.values) m (endT.eval f.values) script f.values

theorem size_ (f:Frame):f.width=size (rad_ f.tag f.d f.n f.m)+1:=congrArg (·+1) (N_eq ..)
theorem limit_pos (f:Frame):0<boundT.eval f.values:=Nat.zero_lt_succ _
theorem height (f:Frame):f.issue<f.width:=by
  let q:=rad_ f.tag f.d f.n f.m;let ws:=f.weights
  have bounds:=root_ok f.tag f.d f.n f.m
  have h:ws.length+1<q:=(iter_fits bounds 0).1
  have qle:q≤size q:=(Nat.le_add_right q _).trans (Nat.le_add_right (base q) _)
  have eq:f.issue=ws.length+1:=congrArg (·+1) ((D_eq ..).trans (length_static f.tag f.d f.n).symm)
  rw [eq];exact (h.trans_le qle).trans_le (size_ f ▸ Nat.le_succ _)

theorem saved_cell (f:Frame) (i j:ℕ) (inside:j<f.width):NativeBinary.memory (f.saved i) (j:ℕ)=f.full i (j:ℕ):=by
  cases i with
  | zero=>exact memory_blank [] j (Or.inr (by simp))
  | succ i=>
    let b:=f.saved (i+1);have len:b.length=f.width:=view_length ..
    have eq:view (NativeBinary.memory b) 0 f.width=b:=(congrArg (view (NativeBinary.memory b) 0) len).symm.trans (memory_view b)
    have bits:=eq.trans (view_ofFn (f.full (i+1)) 0 f.width)
    simpa only [Nat.zero_add] using view_field _ 0 f.width _ bits ⟨j,inside⟩

theorem advanced (f:Frame) (i j:ℕ) (inside:j<f.width):f.after i (j:ℕ)=f.full (i+1) (j:ℕ):=by
  let q:=rad_ f.tag f.d f.n f.m
  have cap:f.width=size q+1:=size_ f
  have data:∀z:ℕ,z≤size q→NativeBinary.memory (f.saved i) (z:ℕ)=f.full i (z:ℕ):=fun z h=>saved_cell f i z (by omega)
  have cell:j<size q+1:=inside.trans_le cap.le
  have same:=congr_row f.tag f.d f.n f.m (NativeBinary.memory (f.saved i)) (f.full i) data j (show j≤size q from Nat.le_of_lt_succ cell)
  have old:=older f.values (next f.tag f.d f.n f.m i) j inside
  have full:f.full (i+1) (j:ℕ)=next f.tag f.d f.n f.m i (j:ℕ):=by
    change rows 0 (f.full i) ((.seq program exporter:Family 5).rows f.values) (j:ℕ)=_
    rw [Family.rows,rows_append];exact old
  exact same.trans full.symm

theorem resumed (f:Frame) (i:ℕ):view (f.after i) 0 f.width=f.saved (i+1):=by
  apply view_congr;intro j hj;rw [Nat.zero_add];exact advanced f i j hj

theorem stopped (f:Frame) (i:ℕ):f.after i 0=true↔f.slots i=[]:=by
  have zero:=advanced f i 0 (size_ f ▸ Nat.zero_lt_succ _)
  change f.after i 0=f.full (i+1) 0 at zero;rw [zero];exact stop_flag ..

theorem issued (f:Frame) (i:ℕ):f.after i (f.issue:ℕ)=true↔∃s ss,f.slots i=s::ss ∧ ss.length=f.weights.length:=by
  rw [advanced f i f.issue (height f)];exact terminal ..

theorem address (f:Frame) (i:ℕ) (s:Slot) (ss:List Slot) (live:f.slots i=s::ss) (done_:ss.length=f.weights.length):
    ∃x:Original.Screened (symbols (labels f.tag) f.d) f.d.val f.n f.m,x.val.val=(digits ss).reverse ∧
      f.bytes i=addressFile (labels f.tag) f.d (Original.address (symbols (labels f.tag) f.d) x.val) (f.n+1).size:=by
  let q:=rad_ f.tag f.d f.n f.m;let ws:=f.weights
  have reps:= (prepared f.tag f.d f.n f.m i).2
  change Represents q ws (f.slots i) (Runtime.memory f.tag f.d f.n f.m (i+1)) at reps
  rw [live] at reps
  have now:Represents q ws (s::ss) (f.after i):=by
    intro j hj
    have eq: f.after i (j:ℕ)=Runtime.memory f.tag f.d f.n f.m (i+1) (j:ℕ):=
      (advanced f i j ((size_ f).symm ▸ Nat.lt_succ_of_lt hj)).trans (same f.tag f.d f.n f.m (i+1) j hj.le)
    rw [eq];exact reps j hj
  obtain ⟨x,values,printed,_⟩:=stored f.tag f.d f.n f.m i s ss (f.after i) live done_ now
  exact ⟨x,values,(chosen script _ _ _ f.values (limit_pos f)).symm.trans printed⟩
end Paper7.NativeDfsBudget.Masked.Runtime.Cursor
#print axioms Paper7.NativeDfsBudget.Masked.Runtime.Cursor.resumed
#print axioms Paper7.NativeDfsBudget.Masked.Runtime.Cursor.address

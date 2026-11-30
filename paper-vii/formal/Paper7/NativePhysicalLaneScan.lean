import Paper7.NativePhysicalGroupScan

/-! The presence test for a group reads both the original binary
edge records and the actual pair of layer symbols. The independent
row and column public bits remain attached to their original edge. -/
namespace Paper7.NativePhysicalSlots.File
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation

structure Lane (α:Type) where
  grid:α
  lim:α
  src:α
  labels:α
  wb:α
  a:α
  ec:α
  packet:α
  d:α
  group:α
  length_:α
deriving Repr

def Lane.map (h:α→γ) (l:Lane α):Lane γ:=
  ⟨h l.grid,h l.lim,h l.src,h l.labels,h l.wb,h l.a,h l.ec,h l.packet,h l.d,h l.group,h l.length_⟩
def Lane.up (l:Lane (Term k)):=l.map Term.up
def Lane.val (l:Lane (Term k)) (v:Fin k→ℕ):=l.map (Term.eval v)
theorem Lane.raised (l:Lane (Term k)) (v:Fin k→ℕ) (j:ℕ):l.up.val (extend v j)=l.val v:=by simp only [Lane.map,Lane.up,Lane.val,Term.lifted]

def Lane.packetBit (l:Lane (Term k)) (row:Bool) (x:Term k):Rel k:=
  findEdge (if row then .row else .col) l.grid l.lim l.src l.wb l.a l.ec l.packet x
def Lane.chosen (l:Lane (Term k)) (row:Bool) (x:Term k):Rel k:=
  .and (findEdge .present l.grid l.lim l.src l.wb l.a l.ec l.packet x)
    (groupRead row l.grid l.lim l.labels l.a l.packet l.d x l.group)
def flags (e:Locations a B E) (p:Fin B) (f:Fin E→Bool) (x:Fin (2^a)):Bool:=
  (List.finRange E).any (fun j=>decide (e j=(p,x)) && f j)

theorem flags_ (e:Locations a B E) (p:Fin B) (f:Fin E→Bool) (x:Fin (2^a)):
    flags e p f x=true ↔ ∃j,e j=(p,x)∧f j=true:=by simp [flags,List.any_eq_true]

def laneMask (row:Bool) (e:Locations a B E) (s:Pairs a B) (p:Fin B) (d:Fin a) (g:Fin 64):Fin (2^a)→Bool:=
  if row then rowMask (fromEdges e) (symbols s d) d.val p g else colMask (fromEdges e) (symbols s d) d.val p g

structure Located (l:Lane ℕ) (m:ℤ→Bool) (C:ℕ) (e:Locations a B E) (Y X:Fin E→Bool)
    (z:Pairs a B) (p:Fin B) (d:Fin a) (g:Fin 64):Prop where
  dyadic:Powers m l.grid l.lim C
  width:l.wb=B.size
  slot:l.a=a
  edges:l.ec=E
  packet:l.packet=p.val
  layer:l.d=d.val
  group:l.group=g.val
  length_:l.length_=2^a
  room:max (max B.size a) (max p.val (2^a))≤l.lim
  alphabet:64≤l.lim
  graphRoom:l.src+(geometry e Y X).length≤C
  graph:view m l.src (geometry e Y X).length=geometry e Y X
  labelsRoom:l.labels+(words z).length≤C
  labels:view m l.labels (words z).length=words z

variable {a B E:ℕ}
theorem Lane.scanned (l:Lane (Term k)) (t:Term k) (row:Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (e:Locations a B E) (Y X:Fin E→Bool) (z:Pairs a B) (p:Fin B) (d:Fin a) (g:Fin 64)
    (h:Located (l.val v) m C e Y X z p d g) (x:Fin (2^a)) (at_:t.eval v=x.val):
    ((l.chosen row t).holds v m C↔laneMask row e z p d g x=true) ∧
    ((l.packetBit row t).holds v m C↔flags e p (if row then Y else X) x=true):=by
  let U:=l.lim.eval v
  have big:max (max B.size a) (max p.val (2^a))≤U:=h.room
  have cap:max (max B.size a) (max p.val x.val)≤U:=max_le ((le_max_left ..).trans big)
    (max_le ((le_max_left ..).trans ((le_max_right ..).trans big)) (x.isLt.le.trans ((le_max_right ..).trans ((le_max_right ..).trans big))))
  have read_ (c:Which):=(finds c l.grid l.lim l.src l.wb l.a l.ec l.packet t v m C e Y X p x h.dyadic
    h.width h.slot h.edges h.packet at_ cap h.graphRoom h.graph)
  have tag:=group_ row l.grid l.lim l.labels l.a l.packet l.d t l.group v m C z p d x g h.dyadic h.slot h.packet
    h.layer at_ h.group (max_le (max_le h.alphabet ((le_max_right ..).trans ((le_max_left ..).trans big)))
      ((le_max_right ..).trans ((le_max_right ..).trans cap))) h.labelsRoom h.labels
  constructor
  · change (_∧_)↔_
    rw [read_ .present,tag];cases row <;>
      simp only [Which.enabled,and_true,laneMask,Bool.false_eq_true,if_true,if_false,rowMask,colMask,mask,Bool.and_eq_true,decide_eq_true_eq,fromEdges,occurs_iff]
  · cases row <;>simp only [Lane.packetBit,Bool.false_eq_true,if_false,if_true,read_,flags_,Which.enabled]
end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.Lane.scanned

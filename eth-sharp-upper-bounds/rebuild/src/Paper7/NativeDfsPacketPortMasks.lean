import Paper7.NativeDfsDirectoryOriginal
/-! Reconstruct the two port masks of a packet at the depth that
created it. Both its selected group and its physical packet number
are read from the original parent graph chooser's computed table. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.PacketPorts
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTable NativeGraphLabels
open NativeDfsNetwork.Scan NativeGraphTrial NativeGraphCounter NativeBinary PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open scoped Classical
attribute [local instance] Classical.propDecidable

def group_ (side:Bool) (x:Fin E→Fin V) (y:Fin E→Fin H) (d:Fin a) (i:Fin E):Fin 64:=
  (if side then (graphTag x y a i).2 else (graphTag x y a i).1) d

def present (side:Bool) (x:Fin E→Fin V) (y:Fin E→Fin H) (d:Fin a) (g:Fin 64) (p:Fin (packets (graphTag x y a))) (i:Fin E):Bool:=
  decide ((placement (graphTag x y a) i).1=p ∧ group_ side x y d i=g)

def matchBit (side:Bool) (P:Ports k) (b u d g p i:Term k):Rel k:=
  .and (atValue (packetId P i) p) (sideTest side P b u d g i)

theorem matched (side:Bool) (P:Ports k) (b u d g p i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin H) (state:Ready P v m cap a x y) (powers:Powers m (b.eval v) (u.eval v) cap)
    (D:Fin a) (G:Fin 64) (pk:Fin (packets (graphTag x y a))) (j:Fin E)
    (di:d.eval v=D.val) (gi:g.eval v=G.val) (pi:p.eval v=pk.val) (ei:i.eval v=j.val) (room:W a≤u.eval v):
    (matchBit side P b u d g p i).holds v m cap ↔ present side x y D G pk j=true:=by
  let tag:=graphTag x y a
  have tag_:=(addresses P i v m cap x y state j ei).1
  have own:=edge_group side P i b u d v m cap x y state j ei D di powers room
  change (atValue (packetId P i) p).holds v m cap ∧ (atValue (extract (sideField side P i) b u d) g).holds v m cap ↔ _
  rw [at_value _ _ _ _ _ _ tag_,at_value _ _ _ _ _ _ own,pi,gi,present,decide_eq_true_eq]
  change pk.val=(placement tag j).1.val ∧ G.val=(group_ side x y D j).val ↔ _
  exact and_congr ⟨fun h=>(Fin.ext h).symm,fun h=>congrArg Fin.val h.symm⟩ ⟨fun h=>(Fin.ext h).symm,fun h=>congrArg Fin.val h.symm⟩

def part (side:Bool) (P:Ports k) (b u d g p:Term k):Plan k:=
  times (P.dims 0) (put (matchBit side P.up b.up u.up d.up g.up p.up index))

theorem emitted (side:Bool) (P:Ports k) (b u d g p:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin H) (state:Ready P v m cap a x y) (powers:Powers m (b.eval v) (u.eval v) cap)
    (D:Fin a) (G:Fin 64) (pk:Fin (packets (graphTag x y a)))
    (di:d.eval v=D.val) (gi:g.eval v=G.val) (pi:p.eval v=pk.val) (room:W a≤u.eval v) (bound:E≤u.eval v):
    text_ (u.eval v) m cap (part side P b u d g p) v=List.ofFn (present side x y D G pk):=by
  rw [part,repeat_ _ _ _ _ _ _ (state.sizes_.1 ▸ bound),state.sizes_.1,←List.map_coe_finRange,List.flatMap_map]
  let out:=present side x y D G pk
  calc (List.finRange E).flatMap _=(List.finRange E).flatMap (fun j=>[out j]):=by
         apply List.flatMap_congr;intro j _;rw [one_];congr 1;apply determined
         exact matched side P.up b.up u.up d.up g.up p.up index (extend v j.val) m cap x y (state.lifted j.val)
           (by simpa only [Term.lifted] using powers) D G pk j ((Term.lifted ..).trans di) ((Term.lifted ..).trans gi)
           ((Term.lifted ..).trans pi) (index_value ..) (by simpa only [Term.lifted] using room)
       _=List.ofFn _:=by rw [←List.map_eq_flatMap,←List.ofFn_eq_map]

end Paper7.NativeDfsNetwork.PacketPorts
#print axioms Paper7.NativeDfsNetwork.PacketPorts.emitted

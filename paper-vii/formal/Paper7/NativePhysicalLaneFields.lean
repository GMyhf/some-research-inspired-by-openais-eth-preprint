import Paper7.NativePhysicalLaneScan
import Paper7.NativePhysicalStreamBytes

/-! Physical slot numbers and their original public literals are extracted in
the original ordering. A hole or a slot in another group emits zero
records, while a retained zero bit occupies an occupied file cell. -/
noncomputable section
namespace Paper7.NativePhysicalSlots.File
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation Stream
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {a B E:ℕ}
def laneLoop (l:Lane (Term k)) (row:Bool) (body:Plan (k+1)):Plan k:=
  maskedLoop l.length_ (l.up.chosen row index) body
def slotWords (l:Lane (Term k)) (row:Bool):Plan k:=
  laneLoop l row (word l.grid.up l.lim.up (l.a.up.plus (.constant 1)) index)
def slotBits (l:Lane (Term k)) (row:Bool):Plan k:=laneLoop l row (put (l.up.packetBit row index))

theorem lane_ (l:Lane (Term k)) (row:Bool) (body:Plan (k+1)) (U:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (e:Locations a B E) (Y X:Fin E→Bool) (z:Pairs a B) (p:Fin B) (d:Fin a) (g:Fin 64)
    (h:Located (l.val v) m C e Y X z p d g) (wide:2^a≤U) (bytes:Fin (2^a)→List Bool)
    (law:∀i:Fin (2^a),laneMask row e z p d g i=true→text_ U m C body (extend v i.val)=bytes i):
    text_ U m C (laneLoop l row body) v=(slots (laneMask row e z p d g)).flatMap bytes:=by
  apply masked_ _ _ _ _ _ _ _ h.length_ wide _ bytes _ law
  intro i;exact (Lane.scanned l.up index row (extend v i.val) m C e Y X z p d g (by rwa [Lane.raised]) i (index_value ..)).1

theorem lane_fields (l:Lane (Term k)) (row:Bool) (U:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (e:Locations a B E) (Y X:Fin E→Bool) (z:Pairs a B) (p:Fin B) (d:Fin a) (g:Fin 64)
    (h:Located (l.val v) m C e Y X z p d g) (wide:2^a≤U):
    let f:=laneMask row e z p d g
    text_ U m C (slotWords l row) v=NativeMoment.indexFile (a+1) (slots f).length (NativeMoment.natFile (fun i=>(physical f i).val)) ∧
    text_ U m C (slotBits l row) v=NativeMoment.flagFile (slots f).length (NativeMoment.boolFile (fun i=>flags e p (if row then Y else X) (physical f i))):=by
  let f:=laneMask row e z p d g
  have natural:a<2^a:=Nat.lt_two_pow_self
  have room:2^a≤l.lim.eval v:=(le_max_right ..).trans ((le_max_right ..).trans h.room)
  have bound (i:Fin (2^a)):i.val<2^(a+1):=i.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  dsimp only
  constructor
  · rw [←slot_words f (a+1) bound];apply lane_ _ _ _ _ _ _ _ e Y X z p d g h wide
    intro i _;let vv:=extend v i.val
    have av:(l.a.up.plus (.constant 1)).eval vv=a+1:=by change l.a.up.eval vv+1=_;rw [Term.lifted];exact congrArg (·+1) h.slot
    have read_:=word_ l.grid.up l.lim.up (l.a.up.plus (.constant 1)) index U vv m C (by simp only [vv,Term.lifted];exact h.dyadic)
      (by rw [av];omega) (by rw [av,Term.lifted];omega) (by rw [index_value,Term.lifted];exact i.isLt.le.trans room)
      (by rw [index_value,av];exact bound i)
    rw [av,index_value] at read_;exact read_
  · rw [←slot_flags f (flags e p (if row then Y else X))];apply lane_ _ _ _ _ _ _ _ e Y X z p d g h wide
    intro i _
    have bit:=(Lane.scanned l.up index row (extend v i.val) m C e Y X z p d g (by rwa [Lane.raised]) i (index_value ..)).2
    rw [one_];exact congrArg (fun b=>[b]) (determined _ _ bit)

end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.lane_fields

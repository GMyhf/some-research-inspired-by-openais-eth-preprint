import Paper7.PermissionBarePortNumber

/-! A clause-side or variable-side occurrence is placed using its
actual reserved-slot lookup. Regular even and paired odd endpoints
are obtained from their one vacant prefix rank and source-side bit.
The same code supports both ordinary and reflected geometries. -/
namespace Paper7.PermissionBarePortField
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open SourceSeats ExposureSeats PermissionExposedFirstFit PermissionBareSegmentAddress
open PermissionBarePhysicalField PermissionBarePortNumber PermissionBareSeedFields
open PermissionBareVacantProgram PermissionBareRecordRelation

def occupied (b:Bool):PermissionBarePhysicalField.Field 8:=allocated start.up count.up bins.up slots.up n₀.up index b
def emptySlot:PermissionBarePhysicalField.Field 8:=vacancy after_.up n₀.up index
def offset (t:Tag):Fin 4:=match t with
  | .old b=>(reservedSlots (.inl b)).2
  | .special j b=>(reservedSlots (.inr (j,b))).2
  | .free j b=>smallOffset (j,b)
def src (t:Tag):PermissionBarePhysicalField.Field 8:=match t with
  | .old b=>occupied (reservedSlots (.inl b)).1
  | .special j b=>occupied (reservedSlots (.inr (j,b))).1
  | .free ..=>emptySlot
def mask (t:Tag):Fin 4:=match t with | .free j _=>evenOffset j | _=>offset t
def port (rev:Bool) (t:Tag):PermissionBarePhysicalField.Field 8:=
  PermissionBareExposureField.program bins.up slots.up (src t) (mask t) (offset t) rev

theorem reserved (rev:Bool) (t:Tag) (u:Segment k 64 b) (v:Fin 7→ℕ) (i:ℕ) (m:ℤ→Bool) (cap:ℕ)
    (Q:bins.eval v=64^k) (R:slots.eval v=reserveCount k b) (same:mask t=offset t)
    (run:Exact (src t) (extend v i) m cap (seed u)):
    Exact (port rev t) (extend v i) m cap (addr (orient rev (seat u (offset t)))):=by
  apply PermissionBareExposureField.mapped _ _ _ _ _ _ u _ _ _ _ ((Term.lifted ..).trans Q) ((Term.lifted ..).trans R) run _ rfl rfl
  rw [same];exact PermissionBareExposureWords.inside .. 

theorem regular (rev:Bool) (j:Fin 2) (s:Bool) {E:Type} (alloc:E×Bool↪Segment k 64 b)
    (core:∀p,Core (cell (seat (alloc p) 0))) (u:Vacant alloc) (v:Fin 7→ℕ) (i:ℕ) (m:ℤ→Bool) (cap:ℕ)
    (Q:bins.eval v=64^k) (R:slots.eval v=reserveCount k b)
    (run:Exact emptySlot (extend v i) m cap (seed u.val)):
    Exact (port rev (.free j s)) (extend v i) m cap
      (addr (orient rev (positions alloc core (.inr (.inr (u,j),s))))):=by
  rw [positions_regular]
  cases s
  · exact PermissionBareExposureField.mapped _ _ _ _ _ _ u.val (evenOffset j) (evenOffset j) rev _ ((Term.lifted ..).trans Q)
      ((Term.lifted ..).trans R) run (PermissionBareExposureWords.inside ..) rfl rfl
  · exact PermissionBareExposureField.mapped _ _ _ _ _ _ u.val (evenOffset j) (oddOffset j) rev _ ((Term.lifted ..).trans Q)
      ((Term.lifted ..).trans R) run ((PermissionBareExposureWords.pair_words ..).trans (PermissionBareExposureWords.inside ..)) rfl rfl

end Paper7.PermissionBarePortField
#print axioms Paper7.PermissionBarePortField.regular

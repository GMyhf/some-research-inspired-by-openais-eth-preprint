import Paper7.NativeDfsGraphPointRequest
import Paper7.CircuitLanguageFields

/-! The centered grid is scanned by integer index. A single failed
residue comparison drops the root and exactly its zero-multiplicity
neighbours, including the case where no point is retained. -/
noncomputable section
namespace Paper7.NativeDfsSchedule.Point.Menu
open NativeMesh NativePole NativeHistogram NativePhysicalSlots NativePhysicalSlots.Stream FinitePrecision
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open CircuitLanguages

def slot (j:Fin (2^(a+1))):Word (a+1):=(j.val:Word (a+1))
def keep (a u:ℕ) (j:Fin (2^(a+1))):Bool:=decide (j.val%2^u≠2^a%2^u)
def listed (a u:ℕ):List (Fin (2^(a+1))):=slots (keep a u)
def file (a u:ℕ):List Bool:=(listed a u).flatMap (fun j=>Fields.unary j.val)

theorem val_slot (j:Fin (2^(a+1))):(slot j).val=j.val:=ZMod.val_natCast_of_lt j.isLt
theorem retained (j:Fin (2^(a+1))):j∈listed a u ↔ slot j≠NativePackets.origin a ∧ level (NativePackets.origin a) (slot j)<u:=by
  let o:=NativePackets.origin a
  have center:o.val=2^a:=ZMod.val_natCast_of_lt (by rw [pow_succ];have pos:=Nat.two_pow_pos a;omega)
  have hit:=level_ball o (slot j) u
  rw [val_slot,center] at hit
  change j∈slots (keep a u) ↔ _
  rw [member,keep,decide_eq_true_eq,ne_eq,hit,not_or,not_le]

theorem unique (a u:ℕ):(listed a u).Nodup:=(List.nodup_finRange _).filter _
def number (t:Points a u):Fin (2^(a+1)):=⟨t.val.val,ZMod.val_lt t.val⟩
theorem number_slot (t:Points a u):slot (number t)=t.val:=ZMod.val_injective _ (val_slot _)
theorem belongs (t:Points a u):number t∈listed a u:=(retained _).2 ((number_slot t).symm ▸ t.property)
def position (t:Points a u):Fin (listed a u).length:=ordinal (keep a u) (number t) ((member ..).mp (belongs t))
def item (i:Fin (listed a u).length):Points a u:=⟨slot ((listed a u).get i),(retained _).mp (List.get_mem ..)⟩
def order (a u:ℕ):Fin (listed a u).length≃Points a u where
  toFun:=item
  invFun:=position
  left_inv i:=by
    have key:number (item i)=(listed a u).get i:=Fin.ext (val_slot _)
    apply Fin.ext;change (listed a u).idxOf (number (item i))=i.val
    rw [key];exact List.idxOf_getElem (unique a u) i.val i.isLt
  right_inv t:=by
    apply Subtype.ext
    have at_:(listed a u).get (position t)=number t:=occupied_ordinal (keep a u) (number t) ((member ..).mp (belongs t))
    exact (congrArg (@slot a) at_).trans (number_slot t)

def menu (K D:Term k):Plan k:=maskedLoop (K.plus K) (.not (.pure_ (sameLow index K.up D.up)))
  (.seq (many index true) (literal [false]))

theorem rendered (K D:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C U a u:ℕ) (lo:K.eval v=2^a) (den:D.eval v=2^u)
    (room:2^(a+1)≤U):text_ U m C (menu K D) v=file a u:=by
  have n:(K.plus K).eval v=2^(a+1):=by change K.eval v+K.eval v=_;rw [lo,pow_succ];omega
  apply masked_ (K.plus K) _ _ U v m C n room (keep a u) (fun i=>Fields.unary i.val)
  · intro i
    change (¬(sameLow index K.up D.up).holds (extend v i.val))↔_
    rw [same_low _ _ _ _ (by rw [Term.lifted,den];exact Nat.two_pow_pos _),index_value,Term.lifted,Term.lifted,lo,den,keep,decide_eq_true_eq]
  · intro i _
    rw [text_,many_ _ _ _ _ _ _ (by rw [index_value];exact i.isLt.le.trans room),literal_,index_value];rfl

end Paper7.NativeDfsSchedule.Point.Menu
#print axioms Paper7.NativeDfsSchedule.Point.Menu.order
#print axioms Paper7.NativeDfsSchedule.Point.Menu.rendered

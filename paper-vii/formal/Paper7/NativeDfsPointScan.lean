import Paper7.NativeDfsPointMenu

/-! Read the two dyadic periods from the generated schedule and print
all retained interpolation nodes, without a point or level on input. -/
noncomputable section
namespace Paper7.NativeDfsSchedule.Point.Menu
open NativeMesh NativePole NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Stream NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter PermissionBareRecordRelation PermissionBarePhysicalField
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def dropMiddle (k:ℕ):Fin (k+1)→Term (k+2):=Fin.lastCases index (fun i=>(Term.var i).up.up)
theorem dropped (v:Fin k→ℕ) (a b:ℕ):Family.Window.args (dropMiddle k) (extend (extend v a) b)=extend v b:=by
  funext i;refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [Family.Window.args,dropMiddle,Fin.lastCases_last,index_value,extend]
  · simp only [Family.Window.args,dropMiddle,Fin.lastCases_castSucc,Term.lifted,Term.eval,extend]

def expose (K D:Cell k):Plan k:=select_ K.test (select_ (D.test.pull (dropMiddle k)) (menu index.up index))
theorem exposed (K D:Cell k) (v:Fin k→ℕ) (m:ℤ→Bool) (C U a u:ℕ)
    (fk:Exact K v m C (2^a)) (fd:Exact D v m C (2^u)) (pK:2^a<U) (pD:2^u<U) (room:2^(a+1)≤U):
    text_ U m C (expose K D) v=file a u:=by
  let w:=extend v (2^a);let h:=extend w (2^u)
  have first_:=selected_ K.test (select_ (D.test.pull (dropMiddle k)) (menu index.up index)) U m C (2^a) v pK (fun i _=>fk.2 i)
  have also (i:ℕ) (_:i<U):(D.test.pull (dropMiddle k)).holds (extend w i) m C ↔ i=2^u:=by
    rw [Rel.pulled];change D.test.holds (Family.Window.args (dropMiddle k) (extend (extend v (2^a)) i)) m C ↔ i=2^u;rw [dropped];exact fd.2 i
  have last_:=selected_ _ (menu index.up index) U m C (2^u) w pD also
  exact first_.trans (last_.trans (rendered index.up index h m C U a u (by rw [show h=extend w (2^u) from rfl,Term.lifted];exact index_value ..) (index_value ..) room))

def residue:Cell 8:=power sourceBudget sourceBudget (levelCell (.var 5))
def limits:Term 8:=sourceBudget.plus (sourceBudget.plus (.constant 1))

theorem original:∃Z:Decider,∃o:Fin Z.k,∃f:Input→Input,∃A b:ℕ,PrintsWithin Z o f (fun n=>A*(n+1)^b) ∧
    ∀(v:Fin 8→ℕ) (raw:List Bool),0<v 4 → v 4≤v 3 → 0<(v 3/v 4).log2 → NativePrinted.leafThreshold (v 3) (v 3/v 4).log2<v 0 →
    let lam:=(v 3/v 4).log2;let a:=NativePrinted.exponent lam (v 5);let u:=NativePrinted.levels lam (v 5)
    f (RawFamily.binarySource (by decide:8≤252) v raw)=Fields.word (file a u):=by
  obtain ⟨Z,o,f,A,b,prep,write⟩:=NativePhysicalSlots.Stream.physical (by decide:8≤252) computed (expose K residue) limits lastRow
  refine ⟨Z,o,f,A,b,prep,?_⟩;intro v raw nz live large active lam a u
  let U:=sourceBudget.eval v;let C:=lastRow.eval v;let m:=rows 0 (memory raw) (computed.rows v)
  obtain ⟨_,pow_,lines⟩:=bank v (memory raw) nz live
  obtain ⟨lev,exp⟩:=lines (.var 5) (by change v 5≤v 5+1;omega)
  have bigger:u≤a:=coordinate
  have kfit:2^a≤U:=(active_grid (v 3) (v 4) (v 5) (v 0) large active).2.2.trans (enough v 0).le
  have dfit:2^u≤U:=(Nat.pow_le_pow_right (by decide:0<(2:ℕ)) bigger).trans kfit
  have eK:Exact K v m C (2^a):=power_of _ _ _ _ _ _ _ pow_ exp kfit
  have eD:Exact residue v m C (2^u):=power_of _ _ _ _ _ _ _ pow_ lev dfit
  have cap:limits.eval v=U+(U+1):=rfl
  have bytes:=exposed K residue v m C (limits.eval v) a u eK eD (by omega) (by omega) (by rw [pow_succ];omega)
  have full:=(write v raw (by rw [cap];omega)).trans bytes
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word full)

end Paper7.NativeDfsSchedule.Point.Menu
#print axioms Paper7.NativeDfsSchedule.Point.Menu.original

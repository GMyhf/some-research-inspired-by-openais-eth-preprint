import Paper7.AlgebraPermissionExposedParameterScan
import Paper7.AlgebraPermissionExposedCompactOwner
import Paper7.AlgebraPermissionExposedRecordWriter

/-! A literal naming an original variable prints its compact pointer
from real input bytes. No rank or compressed variable name is supplied
to the printer. -/
set_option maxHeartbeats 1500000
namespace Paper7.PermissionExposedPhysicalLiteral
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedVariableTest
  PermissionExposedCompactRank PermissionExposedCompactOwner PermissionExposedShiftMachine PermissionExposedWriting
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages.Preparation ResidueVerdict
open NativeBinary CircuitEncoding.Code
open scoped Classical

theorem transport (cap a:ℕ) (xs:List Bool) (old mid out:ℤ→Bool) (space:a+xs.length≤cap+1)
    (same:agree (cap+1) out mid) (st:Writes cap a xs old mid):Writes cap a xs old out:=by
  constructor
  · apply Eq.trans _ st.1;rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i;exact same _ (by omega)
  · intro i hi loc;exact (same _ (by omega)).trans (st.2 _ hi loc)

def writer (w src dst cap:Term d) (sign:Bool→Bool):Family (d+1):=
  PermissionExposedRecordWriter.literal w.up (ResidueSlices.index d) src.up dst.up cap.up sign
def key (B M L N X bank e:Term d) (ref_:Term (d+1)):Family (d+1):=
  PermissionExposedCompactOwner.family B.up M.up L.up N.up X.up bank.up e.up (ResidueSlices.index d) ref_
def family (B M L N X bank e w src dst cap:Term d) (sign:Bool→Bool):Family d:=
  PermissionExposedParameterScan.code (writer w src dst cap sign) (next X) cap (key B M L N X bank e)

theorem written {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (raw:ℤ→Bool) (known:Known F raw)
    (B M L N X bank e w src dst cap:Term d) (sign:Bool→Bool) (v:Fin d→ℕ) (i:Fin (total F))
    (bb:B.eval v=PermissionIndexedFile.width n F.length) (mm:M.eval v=F.length) (ll:L.eval v=(PermissionIndexedFile.write F).length) (nn:X.eval v=n)
    (ee:e.eval v=i.val) (ranks:∀x≤n,∀t≤n,raw (spot (bank.eval v) (n+1) x t)=decide (t=rank (live F) x))
    (storage:bank.eval v+(n+1)*(n+1)≤N.eval v)
    (cursors:L.eval v+(F.length+1)*(L.eval v+1)≤N.eval v) (security:L.eval v+4+3*(B.eval v+1)+1+B.eval v≤N.eval v)
    (small:n≤N.eval v) (begin_:N.eval v≤dst.eval v) (room:dst.eval v+1+w.eval v≤cap.eval v)
    (bits:which F i<2^w.eval v):
    Writes (cap.eval v) (dst.eval v) (sign (raw (src.eval v))::field (w.eval v) (which F i))
      raw (rows 0 raw ((family B M L N X bank e w src dst cap sign).rows v)):=by
  let r:=which F i;let body:=writer w src dst cap sign;let pred:=key B M L N X bank e
  let z:=extend v r
  have id_ (j:ℕ):(ResidueSlices.index d).eval (extend v j)=j:=by simp only [ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  have lv (a:Term d):a.up.eval z=a.eval v:=Term.lifted ..
  have name:(ResidueSlices.index d).eval z=r:=id_ r
  have size_:r≤n:=by
    let ptr:=owner F ((numbering F).symm i)
    have le:=PermissionExposedCompactRank.mono (live F) ptr.isLt.le
    rw [PermissionExposedCompactRank.size] at le
    exact le.trans (by simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun x:Fin n=>x∈Set.range (owner F)))
  have dstraw:=PermissionExposedRecordWriter.literal_bytes w.up (ResidueSlices.index d) src.up dst.up cap.up sign z raw
    (by rw [lv,lv,lv];exact room) (by rw [name,lv];exact bits)
  have off:agree (N.eval v) (rows 0 raw (body.rows z)) raw:=by
    intro j hj;exact dstraw.2 j (by rw [lv];omega) (Or.inl (by rw [lv];omega))
  have keys (j:ℕ) (hj:j<(next X).eval v):Works (N.eval v) (pred (PermissionExposedParameterScan.flag body (next X) cap).up)
      (PermissionExposedParameterScan.flag body (next X) cap).up (extend v j) raw (decide (r=j)):=by
    let f:=PermissionExposedParameterScan.flag body (next X) cap
    let u:=extend v j;have lift_ (a:Term d):a.up.eval u=a.eval v:=Term.lifted ..
    have upto:j≤n:=by change j<X.eval v+1 at hj;omega
    have next_:cap.eval v<f.eval v:=NativeFieldChoice.live_bound body (next X) cap v
    have check:=PermissionExposedCompactOwner.computed F three raw known B.up M.up L.up N.up X.up bank.up e.up (ResidueSlices.index d) f.up u i
      ((lift_ _).trans bb) ((lift_ _).trans mm) ((lift_ _).trans ll) ((lift_ _).trans nn) ((lift_ _).trans ee)
      (by rw [id_];exact upto) (by rw [lift_];exact ranks) (by rw [lift_,lift_];exact storage)
      (by rw [lift_,lift_];exact cursors) (by rw [lift_,lift_,lift_];exact security)
      (by rw [lift_];exact small) (by rw [lift_,lift_];omega)
    rw [lift_,show (ResidueSlices.index d).eval u=j from id_ j] at check
    have flip_:decide (r=j)=decide (j=which F i):=Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,decide_eq_true_eq];exact eq_comm)
    rw [flip_];exact check
  have selected:=PermissionExposedParameterScan.selected body (next X) cap pred v raw (N.eval v) r (by omega)
    (by change r<X.eval v+1;omega) keys off
  apply transport (cap.eval v) (dst.eval v) _ raw (rows 0 raw (body.rows z)) _ (by simp only [List.length_cons,field_length];omega) selected
  simpa only [name,lv] using dstraw

#print axioms written
end Paper7.PermissionExposedPhysicalLiteral

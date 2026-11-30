import Paper7.NativeDfsScanState

/-! Write a child edge from its real parent edge number and side.
The old endpoint is read from the computed incidence rows, its compact
name is read from the prefix count, and the new packet ID is obtained
from the original class and its rank. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Scan
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTable
open NativeGraphLabels NativeGraphTrial NativeGraphWriter NativeGraphCounter NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open PermissionBarePhysicalField PermissionBareRecordRelation PermissionExposedCompactRank

def pin (r:Bool) (P:Ports k) (e:Term k):PermissionBarePhysicalField.Field k:=
  let n:=if r then P.dims 2 else P.dims 1
  ⟨n,.and (.pure_ (less index n.up)) (sees r (P.dims 4).up (P.dims 1).up (P.dims 2).up e.up index)⟩
def endpoint (r:Bool) (x:Fin E→Fin V) (y:Fin E→Fin B) (i:Fin E):ℕ:=if r then (y i).val else (x i).val
theorem pin_value (r:Bool) (P:Ports k) (e:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B)
    (ready:Ready P v m C a x y) (i:Fin E) (ei:e.eval v=i.val):
    Exact (pin r P e) v m C (endpoint r x y i):=by
  let size:=if r then B else V
  let ptr:=endpoint r x y i
  have small:ptr<size:=by cases r;exact (x i).isLt;exact (y i).isLt
  have dim_:(if r then P.dims 2 else P.dims 1).eval v=size:=by cases r;exact ready.sizes_.2.1;exact ready.sizes_.2.2.1
  have id_:(if r then ids y else ids x) i.val=ptr:=by cases r <;>exact original_id _ _
  refine ⟨dim_.symm ▸ small,?_⟩;intro j
  simp only [pin,Rel.holds,less_,Term.lifted,index_value,dim_]
  by_cases bound:j<size
  · rw [and_iff_right bound]
    have p:=sees_ r (P.dims 4).up (P.dims 1).up (P.dims 2).up e.up index (extend v j) m C E (ids x) (ids y)
    simp only [Term.lifted,index_value,ready.sizes_.2.1,ready.sizes_.2.2.1,ei] at p
    exact (p ready.edge i.isLt bound).trans (by rw [id_])
  · exact iff_of_false (fun h=>bound h.1) (fun eq=>bound (eq ▸ small))

def zeroPair:Plan k:=.seq (put no) (put no)
theorem zero_pair (U:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ):text_ U m C zeroPair v=[false,false]:=by
  change text_ U m C (put no) v++text_ U m C (put no) v=_
  rw [one_];simp [no,Stream.yes,Rel.holds,Test.holds]

def oldCode (r:Bool) (P:Ports k) (b u top w e:Term k):Plan k:=
  select_ (pin r P e).test (fieldCode b.up u.up w.up
    (prefixField top.up (numV P).up (keyT r (P.dims 1).up index)))
def record (r:Bool) (P:Ports k) (b u top vw pw e:Term k):Plan k:=
  .seq (oldCode r P b u top vw e) (.seq (fieldCode b u pw (packetId P e)) zeroPair)
def oldIndex (r:Bool) (x:Fin E→Fin V) (y:Fin E→Fin B) (D:Fin a) (G:Fin 64) (e:Fin E):ℕ:=
  PermissionExposedCompactRank.rank (vertices x y D G) (keyNat r V (endpoint r x y e))

theorem record_code (r:Bool) (P:Ports k) (b u top vw pw e:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C U:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin B) (D:Fin a) (G:Fin 64) (state:Counted P b u top v m C x y D G)
    (i:Fin E) (ei:e.eval v=i.val) (lim:u.eval v=U) (vfit:V+B<U) (pfit:packets (graphTag x y a)<U)
    (vw_ :vw.eval v=(childV (rowGroup x y D) (colGroup x y D) G).size) (pw_:pw.eval v=(packets (graphTag x y a)).size)
    (oldfit:oldIndex r x y D G i<childV (rowGroup x y D) (colGroup x y D) G):
    text_ U m C (record r P b u top vw pw e) v=
      CircuitEncoding.Code.field (vw.eval v) (oldIndex r x y D G i)++
        (CircuitEncoding.Code.field (pw.eval v) (placement (graphTag x y a) i).1.val++[false,false]):=by
  let T:=graphTag x y a;let j:=endpoint r x y i;let pos:=keyNat r V j;let old:=oldIndex r x y D G i
  let nv:=childV (rowGroup x y D) (colGroup x y D) G
  have n:(numV P).eval v=V+B:=by change (P.dims 1).eval v+(P.dims 2).eval v=_;rw [state.ready.sizes_.2.1,state.ready.sizes_.2.2.1]
  have bound: j<V+B ∧ pos<V+B:=by cases r <;>dsimp [j,pos,keyNat,endpoint] <;> have l:=(x i).isLt <;>have h:=(y i).isLt <;>omega
  have nvle:nv≤V+B:=Nat.add_le_add (NativePhysicalSlots.count _) (NativePhysicalSlots.count _)
  have room:top.eval v+width (V+B)≤C:=(Nat.le_add_right ..).trans state.room
  have key_:(keyT r (P.dims 1).up index).eval (extend v j)=pos:=by rw [at_key,Term.lifted,index_value,state.ready.sizes_.2.1]
  let z:=extend v j
  let f:=prefixField top.up (numV P).up (keyT r (P.dims 1).up index)
  have old_:Exact f z m C old:=by
    have v_:=prefix_read top.up (numV P).up (keyT r (P.dims 1).up index) z m C (vertices x y D G)
    simp only [z,Term.lifted,n,key_] at v_
    exact v_ state.vertices_ room bound.2.le
  have vwle:vw.eval v≤U:=(vw_ ▸ (Nat.size_le.mpr Nat.lt_two_pow_self)).trans (nvle.trans vfit.le)
  have pwle:pw.eval v≤U:=(pw_ ▸ (Nat.size_le.mpr Nat.lt_two_pow_self)).trans pfit.le
  let small:old<U:=oldfit.trans_le (nvle.trans vfit.le)
  have fits:old<2^vw.eval v:=by rw [vw_];exact oldfit.trans (Nat.size_le.mp le_rfl)
  have one:=field_code b.up u.up vw.up f z m C U old old_
  simp only [z,Term.lifted] at one
  have printed:=one state.powers small vwle (lim ▸ vwle) (lim ▸ small.le) fits
  have real:Exact (pin r P e) v m C j:=pin_value r P e v m C x y state.ready i ei
  have picked:=selected_ (pin r P e).test (fieldCode b.up u.up vw.up f) U m C j v (bound.1.trans vfit) (fun q _=>real.2 q)
  let pid:=(placement T i).1
  have pm:=field_code b u pw (packetId P e) v m C U pid.val (addresses P e v m C x y state.ready i ei).1 state.powers
    (pid.isLt.trans pfit) pwle (lim ▸ pwle) (lim ▸ (pid.isLt.trans pfit).le) (by rw [pw_];exact pid.isLt.trans (Nat.size_le.mp le_rfl))
  change text_ U m C (oldCode r P b u top vw e) v++(_++text_ U m C zeroPair v)=_
  have first_:text_ U m C (oldCode r P b u top vw e) v=CircuitEncoding.Code.field (vw.eval v) old:=picked.trans printed
  rw [pm,zero_pair,first_]
end Paper7.NativeDfsNetwork.Scan
#print axioms Paper7.NativeDfsNetwork.Scan.record_code

import Paper7.NativeHermiteMeshRecords
import Paper7.NativeHermiteMeshSigned
import Paper7.NativeHermiteMeshFlags
import Paper7.NativeHermiteMeshSchedule

/-! The source payload is generated register by register on the whole
centered grid, with an actual dyadic-order flag in every table cell. -/
noncomputable section
namespace Paper7.NativeHermiteMachine.Mesh
open NativePhysicalSlots.File NativePhysicalSlots.Stream NativeMoment NativeBinary FinitePrecision
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
attribute [local instance] Classical.propDecidable

def nodeRun (q b lim w L:Term k):Plan k:=times q (signedWord b.up lim.up w.up index L.up)
def flagRun (q d b lim w L u h:Term k):Plan k:=times q (times d.up (flagWord w.up.up
  (active b.up.up lim.up.up index.up L.up.up u.up.up h.up.up index)))
def payload (q d b lim w L u h:Term k):Plan k:=.seq (.seq (.seq (flagWord w no) (flagWord w yes))
  (nodeRun q b lim w L)) (flagRun q d b lim w L u h)

theorem nodes_run (q b lim w L:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C U a:ℕ)
    (grid:Powers m (b.eval v) (lim.eval v) C) (radius:L.eval v=2^a) (period:q.eval v=2^(a+1))
    (wfit:a≤w.eval v) (steps:lim.eval v≤U) (qw:q.eval v≤lim.eval v) (ww:w.eval v≤lim.eval v):
    text_ U m C (nodeRun q b lim w L) v=blocks (2^(a+1)) (fun i=>encode (w.eval v) (coord a i:Word (w.eval v))):=by
  rw [nodeRun,repeat_ _ _ _ _ _ _ (qw.trans steps),period]
  apply List.flatMap_congr;intro i hi;have ix:=List.mem_range.mp hi
  have lab:L.eval v≤lim.eval v:=by rw [radius];apply le_trans _ (period ▸ qw);exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have each:=signed_word b.up lim.up w.up index L.up U (extend v i) m C
  simp only [Term.lifted,index_value] at each
  have iy:L.eval v≤2^w.eval v:=by rw [radius];exact Nat.pow_le_pow_right (by decide:0<2) wfit
  have out:=each grid (ww.trans steps) ww (ix.le.trans (period ▸ qw)) lab iy
  have width_:w.up.eval (extend v i)=w.eval v:=Term.lifted ..
  let Y:=L.eval v
  have val_:((i:ℤ)-(Y:ℤ))=coord a i:=by rw [coord,show Y=2^a from radius]
  apply out.trans
  exact (congrArg (fun n:ℕ=>encode n (((i:ℤ)-(Y:ℤ):ℤ):Word n)) width_).trans
    (congrArg (fun z:ℤ=>encode (w.eval v) (z:Word (w.eval v))) val_)

theorem flags_run (q d b lim w L u h:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C U a:ℕ)
    (grid:Powers m (b.eval v) (lim.eval v) C) (radius:L.eval v=2^a) (period:q.eval v=2^(a+1)) (positive:0<w.eval v)
    (cap:lim.eval v≤U) (qw:q.eval v≤lim.eval v) (dw:d.eval v≤lim.eval v) (ww:w.eval v≤lim.eval v):
    text_ U m C (flagRun q d b lim w L u h) v=blocks (2^(a+1)) (fun i=>blocks (d.eval v) (fun j=>
      encode (w.eval v) ((if j<orderAt a (u.eval v) (h.eval v) i then 1 else 0:ℤ):Word (w.eval v)))):=by
  rw [flagRun,repeat_ _ _ _ _ _ _ (qw.trans cap),period]
  apply List.flatMap_congr;intro i hi;have ix:=List.mem_range.mp hi
  rw [repeat_ _ _ _ _ _ _ (by rw [Term.lifted];exact dw.trans cap),Term.lifted]
  apply List.flatMap_congr;intro j _
  let env:=extend (extend v i) j
  let f:=active b.up.up lim.up.up index.up L.up.up u.up.up h.up.up index
  have at_:=active_ b.up.up lim.up.up index.up L.up.up u.up.up h.up.up index env m C a
  simp only [env,Term.lifted,index_value] at at_
  have enough:2^a≤lim.eval v:=(Nat.pow_le_pow_right (by decide:0<2) (Nat.le_succ a)).trans (period ▸ qw)
  have hit:f.holds env m C ↔ j<orderAt a (u.eval v) (h.eval v) i:=at_ grid ix radius enough
  have out:=flag_word w.up.up f env m C U _ hit
  simp only [env,Term.lifted] at out
  have width_:w.up.up.eval env=w.eval v:=by simp only [env,Term.lifted]
  apply (out positive (ww.trans cap)).trans
  exact congrArg (fun n:ℕ=>encode n ((if j<orderAt a (u.eval v) (h.eval v) i then 1 else 0:ℤ):Word n)) width_

theorem payload_ (q d b lim w L u h:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C U a:ℕ)
    (grid:Powers m (b.eval v) (lim.eval v) C) (radius:L.eval v=2^a) (period:q.eval v=2^(a+1))
    (bound:d.eval v=h.eval v*u.eval v) (wfit:a≤w.eval v) (positive:0<w.eval v)
    (cap:lim.eval v≤U) (qw:q.eval v≤lim.eval v) (dw:d.eval v≤lim.eval v) (ww:w.eval v≤lim.eval v):
    text_ U m C (payload q d b lim w L u h) v=words (w.eval v) (2^(a+1)) (d.eval v) (coord a) (orderAt a (u.eval v) (h.eval v)):=by
  have prior:=flag_word w no v m C U False (iff_false_intro (fun h=>h (yes_ ..))) positive (ww.trans cap)
  have last_:=flag_word w yes v m C U True (iff_true_intro (yes_ ..)) positive (ww.trans cap)
  simp only [if_true,if_false,Int.cast_zero,Int.cast_one] at prior last_
  rw [payload,text_,text_,text_,prior,last_,nodes_run q b lim w L v m C U a grid radius period wfit cap qw ww,
    flags_run q d b lim w L u h v m C U a grid radius period positive cap qw dw ww,word_parts]
  exact fun z _=>bound ▸ bounded_order a _ _ z
end Paper7.NativeHermiteMachine.Mesh
#print axioms Paper7.NativeHermiteMachine.Mesh.payload_

import Paper7.AlgebraPermissionExposedWritePositions
import Paper7.AlgebraPermissionExposedLinkKind

/-! Every original occurrence emits its complete ordered chain of transfer
records. Address strides include the two sign bits and all unary and
MSB pointer bytes. -/
set_option maxHeartbeats 1500000
namespace Paper7.PermissionExposedLinkBlocks
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedUsed PermissionExposedCompactRank
  PermissionExposedSourceLocation PermissionExposedWriting PermissionExposedCompactOwner
  PermissionExposedSubdivisionBytes PermissionExposedPathLetters PermissionExposedWriteLoop
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter CircuitLanguages.Preparation
open CircuitEncoding.Code
open scoped Classical

def line (a:Layout d) (V e x y z w dst cap:Term d):Family d:=
  .each (lengthT x y z) (PermissionExposedLinkWriter.program a.up V.up e.up x.up y.up z.up (idx d) w.up
    (advance dst.up (idx d) (stride w.up)) cap.up)

theorem line_bytes {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d) (V e x y z w dst cap:Term d)
    (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m) (i:Fin (total F))
    (used:V.eval v=Fintype.card (Used F)) (id_:e.eval v=i.val) (bits:V.eval v+(lengthT x y z).eval v*total F≤2^w.eval v)
    (space:a.end_.eval v≤dst.eval v) (room:dst.eval v+(lengthT x y z).eval v*(2*w.eval v+5)≤cap.eval v):
    let b:=block (V.eval v) (which F i) i.val (x.eval v) (y.eval v) (z.eval v) (w.eval v)
    Writes (cap.eval v) (dst.eval v) (tape b ((lengthT x y z).eval v)) m (rows 0 m ((line a V e x y z w dst cap).rows v)):=by
  dsimp only
  let b:=block (V.eval v) (which F i) i.val (x.eval v) (y.eval v) (z.eval v) (w.eval v)
  let k:=(lengthT x y z).eval v
  let s:=2*w.eval v+5
  have stride_ (t:ℕ):(tape b t).length=t*s:=PermissionExposedRecordScan.tlen b t s (fun j _=>block_length ..)
  let body:=PermissionExposedLinkWriter.program a.up V.up e.up x.up y.up z.up (idx d) w.up
    (advance dst.up (idx d) (stride w.up)) cap.up
  apply PermissionExposedWriteLoop.printed (lengthT x y z) body v m (a.end_.eval v) _ _ b space (by rw [stride_];exact room)
  intro j hj mem save
  let u:=extend v j
  have lv (c:Term d):c.up.eval u=c.eval v:=Term.lifted ..
  have prev:=PermissionExposedSourceLocation.lift (retained h save) j
  let dest:=advance dst.up (idx d) (stride w.up)
  have dest_:dest.eval u=dst.eval v+j*s:=by rw [advance_eval,idx_eval,stride_eval,lv,lv]
  have dep:(lengthT x.up y.up z.up).eval u=k:=by rw [len_eval,lv,lv,lv];exact (len_eval x y z v).symm
  have jj:(idx d).eval u=j:=idx_eval .. 
  have money:dst.eval v+(j+1)*s≤cap.eval v:=(Nat.add_le_add_left (Nat.mul_le_mul_right s hj) _).trans room
  have step:=PermissionExposedLinkKind.written F three a.up V.up e.up x.up y.up z.up (idx d) w.up dest cap.up u mem prev i
    ((lv _).trans used) ((lv _).trans id_) (by rw [jj,dep];exact hj) (by rw [lv,dep,lv];exact bits)
    (by rw [dest_];change a.end_.up.eval u≤_;rw [lv];exact space.trans (Nat.le_add_right ..))
    (by rw [dest_,lv,lv];rw [Nat.succ_mul] at money;dsimp only [s] at *;omega)
  have kk:k=length (x.eval v) (y.eval v) (z.eval v):=len_eval ..
  change Writes (cap.eval v) (dst.eval v+(tape b j).length) (b j) mem (rows 0 mem (body.rows u))
  rw [stride_]
  change Writes _ _ (two _ _ _ _) _ _ at step
  simp only [lv,dep,dest_,jj,kk] at step
  exact step

def program (a:Layout d) (V h x y z w dst cap:Term d):Family d:=
  .each h (line a.up V.up (idx d) x.up y.up z.up w.up
    (advance dst.up (idx d) ((lengthT x.up y.up z.up).times (stride w.up))) cap.up)
noncomputable def compact {n:ℕ} (F:CNF (Fin n)) (i:ℕ):ℕ:=if h:i<total F then which F ⟨i,h⟩ else 0
def bytes_ (owner:ℕ→ℕ) (V h x y z w:ℕ):List Bool:=
  tape (fun e=>tape (block V (owner e) e x y z w) (length x y z)) h

theorem all_bytes {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d) (V H x y z w dst cap:Term d)
    (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m) (used:V.eval v=Fintype.card (Used F)) (num:H.eval v=total F)
    (bits:V.eval v+(lengthT x y z).eval v*total F≤2^w.eval v) (space:a.end_.eval v≤dst.eval v)
    (room:dst.eval v+H.eval v*((lengthT x y z).eval v*(2*w.eval v+5))≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (bytes_ (compact F) (V.eval v) (H.eval v) (x.eval v) (y.eval v) (z.eval v) (w.eval v))
      m (rows 0 m ((program a V H x y z w dst cap).rows v)):=by
  let k:=length (x.eval v) (y.eval v) (z.eval v);let s:=2*w.eval v+5
  let b:=fun e=>tape (block (V.eval v) (compact F e) e (x.eval v) (y.eval v) (z.eval v) (w.eval v)) k
  have kk:(lengthT x y z).eval v=k:=len_eval ..
  have stride_ (t:ℕ):(tape b t).length=t*(k*s):=
    PermissionExposedRecordScan.tlen b t _ (fun e _=>PermissionExposedRecordScan.tlen _ k _ (fun j _=>block_length ..))
  let body:=line a.up V.up (idx d) x.up y.up z.up w.up
    (advance dst.up (idx d) ((lengthT x.up y.up z.up).times (stride w.up))) cap.up
  apply PermissionExposedWriteLoop.printed H body v m (a.end_.eval v) _ _ b space (by rw [stride_];rwa [kk] at room)
  intro e he mem save
  let u:=extend v e
  have lv (c:Term d):c.up.eval u=c.eval v:=Term.lifted ..
  have prev:=PermissionExposedSourceLocation.lift (retained h save) e
  let i:Fin (total F):=⟨e,he.trans_eq num⟩
  have named:compact F e=which F i:=dif_pos i.isLt
  have dep:(lengthT x.up y.up z.up).eval u=k:=by rw [len_eval,lv,lv,lv]
  let dest:=advance dst.up (idx d) ((lengthT x.up y.up z.up).times (stride w.up))
  have dest_:dest.eval u=dst.eval v+e*(k*s):=by rw [advance_eval,idx_eval,Term.times_value,dep,stride_eval,lv,lv]
  have money:dst.eval v+(e+1)*(k*s)≤cap.eval v:=(Nat.add_le_add_left (Nat.mul_le_mul_right (k*s) he) _).trans (by rwa [kk] at room)
  have step:=line_bytes F three a.up V.up (idx d) x.up y.up z.up w.up dest cap.up u mem prev i ((lv _).trans used)
    (idx_eval ..) (by rw [dep,lv,lv];rwa [kk] at bits) (by rw [dest_];change a.end_.up.eval u≤_;rw [lv];exact space.trans (Nat.le_add_right ..))
    (by rw [dest_,dep,lv,lv];rw [Nat.succ_mul] at money;dsimp only [s] at *;omega)
  simpa only [stride_,b,named,lv,dep,dest_] using step

#print axioms all_bytes
end Paper7.PermissionExposedLinkBlocks

import Paper7.AlgebraPermissionExposedByteRows
import Paper7.AlgebraPermissionExposedRecordWriter

/-! A pair of differently filled output windows identifies precisely
each genuine byte, including zero. The resulting activity/value pairs
emit true followed by the bit for every byte and one false terminator. -/
namespace Paper7.PermissionExposedFramedFile
open PermissionExposedWriting PermissionExposedLinkBlocks PermissionExposedWriteLoop NativeBinary
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def functions:List (Bool→Bool→Bool):=[(·==·),fun _ _=>true,(·==·),fun x _=>x]
def chunk (xs:List Bool) (j:ℕ):List Bool:=
  let lo:=xs[j]?.getD false;let hi:=xs[j]?.getD true
  [lo==hi,true,lo==hi,lo]
def bytes (xs:List Bool) (n:ℕ):=tape (chunk xs) n++[true,false]
theorem span (xs:List Bool) (n:ℕ):(bytes xs n).length=4*n+2:=by
  rw [bytes,List.length_append,PermissionExposedRecordScan.tlen (chunk xs) n 4 (fun _ _=>rfl)]
  change n*4+2=4*n+2;rw [Nat.mul_comm]
def start (dst j:Term d):=dst.plus ((Term.constant 4).times j)
theorem start_eval (dst j:Term d) (v:Fin d→ℕ):(start dst j).eval v=dst.eval v+4*j.eval v:=by
  simp only [start,Term.plus,Term.times_value,Term.eval,Bin.eval]
def data (n l r dst:Term d):Family d:=
  .each n (PermissionExposedByteRows.write (l.up.plus (idx d)) (r.up.plus (idx d)) (start dst.up (idx d)) functions)
def program (n l r dst:Term d):Family d:=.seq (data n l r dst) (PermissionExposedRecordWriter.unary (.constant 1) (start dst n))

theorem printed (n l r dst:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (xs:List Bool) (cap:ℕ)
    (left:l.eval v+n.eval v≤dst.eval v) (right:r.eval v+n.eval v≤dst.eval v)
    (low:∀j<n.eval v,m (l.eval v+j:ℕ)=xs[j]?.getD false)
    (high:∀j<n.eval v,m (r.eval v+j:ℕ)=xs[j]?.getD true) (room:dst.eval v+4*n.eval v+2≤cap):
    Writes cap (dst.eval v) (bytes xs (n.eval v)) m (rows 0 m ((program n l r dst).rows v)):=by
  let mid:=rows 0 m ((data n l r dst).rows v)
  have len (t:ℕ):(tape (chunk xs) t).length=4*t:=(PermissionExposedRecordScan.tlen (chunk xs) t 4 (fun _ _=>rfl)).trans (Nat.mul_comm ..)
  have part:Writes cap (dst.eval v) (tape (chunk xs) (n.eval v)) m mid:=by
    apply PermissionExposedWriteLoop.printed n _ v m (dst.eval v) _ _ _ le_rfl (by rw [len];omega)
    intro j hj mem before
    let t:=extend v j
    have lv (T:Term d):T.up.eval t=T.eval v:=Term.lifted ..
    have ix:(idx d).eval t=j:=idx_eval ..
    have lz:(l.up.plus (idx d)).eval t=l.eval v+j:=by change l.up.eval t+(idx d).eval t=_;rw [lv,ix]
    have rz:(r.up.plus (idx d)).eval t=r.eval v+j:=by change r.up.eval t+(idx d).eval t=_;rw [lv,ix]
    have dz:(start dst.up (idx d)).eval t=dst.eval v+4*j:=by rw [start_eval,lv,ix]
    have at_l:mem ((l.up.plus (idx d)).eval t)=xs[j]?.getD false:=by rw [lz,before _ (by omega),low j hj]
    have at_r:mem ((r.up.plus (idx d)).eval t)=xs[j]?.getD true:=by rw [rz,before _ (by omega),high j hj]
    have out:=PermissionExposedByteRows.written functions (l.up.plus (idx d)) (r.up.plus (idx d)) (start dst.up (idx d)) t mem cap
      (by rw [lz,dz];omega) (by rw [rz,dz];omega) (by rw [dz];change dst.eval v+4*j+4≤cap;omega)
    rw [at_l,at_r,dz] at out
    rw [len];exact out
  have final:=PermissionExposedRecordWriter.unary_bytes (.constant 1) (start dst n) v mid cap (by rw [start_eval];change dst.eval v+4*n.eval v+1≤cap;omega)
  rw [start_eval,←len] at final
  apply PermissionExposedWriting.append _ _ _ [true,false] m mid _ (by rw [len];omega) part
  simpa only [program,Family.rows,rows_append,mid] using final

#print axioms printed
end Paper7.PermissionExposedFramedFile

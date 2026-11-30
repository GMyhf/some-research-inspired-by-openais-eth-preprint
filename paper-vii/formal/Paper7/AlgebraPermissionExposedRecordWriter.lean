import Paper7.AlgebraPermissionExposedWriting
import Paper7.AlgebraPermissionExposedInputFile

/-! The actual original header and signed literal fields are written
at successive positions on one tape. The sign may be copied directly
from an original occurrence or computed from the fixed transfer row. -/
namespace Paper7.PermissionExposedRecordWriter
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat NativeBinary
  PermissionExposedWriting CircuitEncoding.Code

def inc (a:Term d):=a.plus (.constant 1)
def unary (k a:Term d):Family d:=
  .seq (repeat_ k a true) (single a (a.plus k) (fun _=>false))
theorem unary_bytes (k a:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (cap:ℕ) (room:a.eval v+k.eval v≤cap):
    Writes cap (a.eval v) (List.replicate (k.eval v) true++[false]) m (rows 0 m ((unary k a).rows v)):=by
  let mid:=rows 0 m ((repeat_ k a true).rows v)
  have first_:=repeated k a true v m cap
  have second:=bit a (a.plus k) (fun _=>false) v mid cap
  apply PermissionExposedWriting.append cap _ _ _ m mid _ (by rwa [List.length_replicate]) first_
  simpa only [List.length_replicate,unary,Family.rows,rows_append] using second

def literal (w n src a cap:Term d) (f:Bool→Bool):Family d:=
  .seq (single src a f) (PermissionExposedWriteField.write w n (inc a) cap)
theorem literal_bytes (w n src a cap:Term d) (f:Bool→Bool) (v:Fin d→ℕ) (m:ℤ→Bool)
    (room:a.eval v+1+w.eval v≤cap.eval v) (fits:n.eval v<2^w.eval v):
    Writes (cap.eval v) (a.eval v) (f (m (src.eval v))::field (w.eval v) (n.eval v)) m
      (rows 0 m ((literal w n src a cap f).rows v)):=by
  let mid:=rows 0 m ((single src a f).rows v)
  have first_:=bit src a f v m (cap.eval v)
  have second:=field_ w n (inc a) cap v mid room fits
  change Writes _ _ ([f (m (src.eval v))]++_) m _
  apply PermissionExposedWriting.append _ _ _ _ m mid _ (by simp;omega) first_
  exact second

def start (a w:Term d):=inc (a.plus w)
def header (w n m a cap:Term d):Family d:=
  .seq (.seq (unary w a) (PermissionExposedWriteField.write w n (start a w) cap))
    (PermissionExposedWriteField.write w m ((start a w).plus w) cap)
theorem header_bytes (w n c a cap:Term d) (v:Fin d→ℕ) (m:ℤ→Bool)
    (bound:a.eval v+1+3*w.eval v≤cap.eval v) (nv:n.eval v<2^w.eval v) (cv:c.eval v<2^w.eval v):
    Writes (cap.eval v) (a.eval v) (PermissionExposedInputFile.header (n.eval v) (c.eval v) (w.eval v))
      m (rows 0 m ((header w n c a cap).rows v)):=by
  let u:=List.replicate (w.eval v) true++[false]
  let f:=field (w.eval v) (n.eval v)
  let M:=rows 0 m ((unary w a).rows v)
  let S:=rows 0 M ((PermissionExposedWriteField.write w n (start a w) cap).rows v)
  have ul:u.length=w.eval v+1:=by simp [u]
  have al:(start a w).eval v=a.eval v+u.length:=by rw [ul];change a.eval v+w.eval v+1=_;omega
  have bl:((start a w).plus w).eval v=a.eval v+(u++f).length:=by
    change (start a w).eval v+w.eval v=_
    have len:(u++f).length=u.length+w.eval v:=(List.length_append).trans (congrArg (u.length+·) (show f.length=w.eval v from field_length ..))
    rw [al,len];omega
  obtain first_:=unary_bytes w a v m (cap.eval v) (by omega)
  have second:=field_ w n (start a w) cap v M (by rw [al,ul];omega) nv
  have third:=field_ w c ((start a w).plus w) cap v S (by rw [bl,List.length_append,ul,show f.length=w.eval v from field_length ..];omega) cv
  rw [al] at second;rw [bl] at third
  have left_:=PermissionExposedWriting.append (cap.eval v) (a.eval v) u f m M S (by rw [ul];omega) first_ second
  apply PermissionExposedWriting.append (cap.eval v) (a.eval v) (u++f) _ m S _ (by rw [List.length_append,ul,show f.length=w.eval v from field_length ..];omega) left_
  simpa only [header,Family.rows,rows_append,S,M] using third

#print axioms header_bytes
#print axioms literal_bytes
end Paper7.PermissionExposedRecordWriter

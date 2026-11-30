import Paper7.AlgebraPermissionExposedFrameMemory

/-! A complete self-delimiting query is copied into one fixed-size
frame. Two physical executions distinguish its genuine trailing zeros
from unwritten cells. Both temporary windows are then cleared. -/
namespace Paper7.PermissionExposedProtectedFrame
open PermissionExposedWriting PermissionExposedFrameMemory NativeBinary
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree

def two (n:Term d):=(Term.constant 2).times n
def second (n a:Term d):=a.plus n
def fields (n a:Term d):=a.plus (two n)
def left (A:Term d→Family d) (n a:Term d):=PermissionExposedSentinel.program A n a false
def right (A:Term d→Family d) (n a:Term d):=PermissionExposedSentinel.program A n (second n a) true
def bytes (xs:List Bool) (n:ℕ):=List.replicate (2*n) false++PermissionExposedFramedFile.bytes xs n
theorem span (xs:List Bool) (n:ℕ):(bytes xs n).length=6*n+2:=by rw [bytes,List.length_append,List.length_replicate,PermissionExposedFramedFile.span];omega
def program (A:Term d→Family d) (n a:Term d):Family d:=
  .seq (.seq (.seq (left A n a) (right A n a))
    (PermissionExposedFramedFile.program n a (second n a) (fields n a))) (repeat_ (two n) a false)

theorem printed (A:Term d→Family d) (n a:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (xs:List Bool) (N cap:ℕ)
    (source:N≤a.eval v) (fits:xs.length≤n.eval v) (room:a.eval v+6*n.eval v+2≤cap)
    (file:∀t:Term d,N≤t.eval v→t.eval v+n.eval v≤cap→∀q,agree N q m→Writes cap (t.eval v) xs q (rows 0 q ((A t).rows v))):
    Writes cap (a.eval v) (bytes xs (n.eval v)) m (rows 0 m ((program A n a).rows v)):=by
  let l:=PermissionExposedSentinel.pad xs (n.eval v) false;let r:=PermissionExposedSentinel.pad xs (n.eval v) true
  let s:=second n a;let b:=fields n a;let digits:=PermissionExposedFramedFile.bytes xs (n.eval v)
  let first:=rows 0 m ((left A n a).rows v);let both:=rows 0 first ((right A n a).rows v)
  let parsed:=rows 0 both ((PermissionExposedFramedFile.program n a s b).rows v)
  have ll:l.length=n.eval v:=PermissionExposedSentinel.pad_length .. 
  have rl:r.length=n.eval v:=PermissionExposedSentinel.pad_length ..
  have sv:s.eval v=a.eval v+n.eval v:=rfl
  have bv:b.eval v=a.eval v+2*n.eval v:=by change a.eval v+((Term.constant 2).times n).eval v=_;rw [Term.times_value];rfl
  have dv:digits.length=4*n.eval v+2:=PermissionExposedFramedFile.span ..
  have lW:Writes cap (a.eval v) l m first:=PermissionExposedSentinel.written A n a false v m xs N cap source (by omega) fits (file a source (by omega))
  have preserve:agree N first m:=fun i hi=>lW.2 i (by omega) (Or.inl (by omega))
  have rW:Writes cap (s.eval v) r first both:=PermissionExposedSentinel.written A n s true v first xs N cap (by omega) (by omega) fits
    (fun q mem=>file s (by omega) (by omega) q (fun i hi=>(mem i hi).trans (preserve i hi)))
  have low (j:ℕ) (hj:j<n.eval v):both (a.eval v+j:ℕ)=xs[j]?.getD false:=
    (rW.2 _ (by omega) (Or.inl (by omega))).trans (pad_read lW j hj)
  have read_:=PermissionExposedFramedFile.printed n a s b v both xs cap (by omega) (by omega) low
    (fun j hj=>pad_read rW j hj) (by omega)
  have right_:s.eval v=a.eval v+l.length:=by rw [ll,sv]
  have at_:b.eval v=a.eval v+(l++r).length:=by rw [bv,List.length_append,ll,rl];omega
  rw [right_] at rW
  have bothW:=PermissionExposedWriting.append cap (a.eval v) l r m first both (by omega) lW rW
  rw [at_] at read_
  have full:=PermissionExposedWriting.append cap (a.eval v) (l++r) digits m both parsed (by rw [List.length_append,ll,rl];omega) bothW read_
  let clear:=List.replicate (2*n.eval v) false
  have clearLen:clear.length=2*n.eval v:=List.length_replicate
  have reset:=repeated (two n) a false v parsed cap
  have tn:(two n).eval v=2*n.eval v:=by rw [two,Term.times_value];rfl
  rw [tn] at reset
  have final:=replaceFront cap (a.eval v) (l++r) digits clear m parsed _ (by rw [List.length_append,ll,rl,clearLen];omega)
    (by rw [List.length_append,List.length_append,ll,rl,dv];omega) full reset
  simpa only [program,Family.rows,rows_append,parsed,both,first,bytes,clear,digits,b,s] using final

#print axioms printed
end Paper7.PermissionExposedProtectedFrame

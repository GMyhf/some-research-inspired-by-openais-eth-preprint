import Paper7.AlgebraPermissionExposedRecordWriter
import Paper7.AlgebraPermissionExposedWriteLoop
import Paper7.AlgebraPermissionExposedNamedFile

/-! Print every positive singleton in its actual row position with a
fixed-width variable pointer. The family needs only the old variable
count and the measured number of private fillers. -/
namespace Paper7.PermissionExposedPositiveSerializer
open DefinitionalCNF PermissionIndexedFile PermissionExposedInputFile PermissionExposedNamedFile
  PermissionExposedWriting PermissionExposedRecordWriter PermissionExposedWriteLoop CircuitEncoding.Code
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages.Preparation

def block (w x:ℕ):List Bool:=[true,false,true]++field w x
theorem len (w x:ℕ):(block w x).length=w+3:=by simp [block,field_length]

theorem bytes (w s u:ℕ):clauses w (tail_ s u)=tape (fun j=>block w (s+j)) u:=by
  rw [rows_eq]
  have inds:(List.range u)=List.ofFn (fun j:Fin u=>j.val):=by
    apply List.ext_getElem (by simp);intro j hj hk;simp
  simp only [tape,inds,tail_,List.flatMap_def,List.map_ofFn,Function.comp_def]
  apply congrArg List.flatten;apply congrArg List.ofFn;funext j
  simp [row,PermissionFileAddress.row,literals,block,Fin.natAdd]

theorem distance (w s u:ℕ):(tape (fun j=>block w (s+j)) u).length=u*(w+3):=by
  induction u with
  | zero=>simp [tape]
  | succ u ih=>rw [extend_,List.length_append,ih,len,Nat.succ_mul]

def one (w x a top:Term d):Family d:=
  .seq (unary (.constant 1) a) (literal w x a (a.plus (.constant 2)) top (fun _=>true))
theorem one_row (w x a top:Term d) (v:Fin d→ℕ) (m:ℤ→Bool)
    (room:a.eval v+w.eval v+3≤top.eval v) (fits:x.eval v<2^w.eval v):
    Writes (top.eval v) (a.eval v) (block (w.eval v) (x.eval v)) m (rows 0 m ((one w x a top).rows v)):=by
  let mid:=rows 0 m ((PermissionExposedRecordWriter.unary (.constant 1) a).rows v)
  have left:=unary_bytes (.constant 1) a v m (top.eval v) (by change a.eval v+1≤_;omega)
  have right:=literal_bytes w x a (a.plus (.constant 2)) top (fun _=>true) v mid (by change a.eval v+2+1+w.eval v≤_;omega) fits
  change Writes _ _ ([true,false]++(true::field (w.eval v) (x.eval v))) m _
  apply PermissionExposedWriting.append (top.eval v) (a.eval v) [true,false] (true::field (w.eval v) (x.eval v)) m mid _ (by change a.eval v+2≤_;omega) left
  exact right

def position (a w j:Term d):=a.plus (j.times (w.plus (.constant 3)))
def body (w s a top:Term d):Family (d+1):=let j:=ResidueSlices.index d
  one w.up (s.up.plus j) (position a.up w.up j) top.up
def family (w s u a top:Term d):Family d:=.each u (body w s a top)

theorem printed (w s u a top:Term d) (v:Fin d→ℕ) (m:ℤ→Bool)
    (room:a.eval v+u.eval v*(w.eval v+3)≤top.eval v) (fits:s.eval v+u.eval v≤2^w.eval v):
    Writes (top.eval v) (a.eval v) (clauses (w.eval v) (tail_ (s.eval v) (u.eval v))) m
      (rows 0 m ((family w s u a top).rows v)):=by
  rw [bytes]
  apply PermissionExposedWriteLoop.printed u (body w s a top) v m 0 (a.eval v) (top.eval v) _ (Nat.zero_le _) (by rwa [distance])
  intro j hj old _
  let e:=extend v j;let k:=ResidueSlices.index d
  have sv:s.up.eval e=s.eval v:=Term.lifted ..
  have wv:w.up.eval e=w.eval v:=Term.lifted ..
  have tv:top.up.eval e=top.eval v:=Term.lifted ..
  have av:a.up.eval e=a.eval v:=Term.lifted ..
  have jv:k.eval e=j:=by simp only [e,k,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  have dst:(position a.up w.up k).eval e=a.eval v+j*(w.eval v+3):=by
    simp only [position,Term.plus,Term.times_value,Term.eval,Bin.eval,av,wv,jv]
  have name_:(s.up.plus k).eval e=s.eval v+j:=by change s.up.eval e+k.eval e=_;rw [sv,jv]
  have full: (j+1)*(w.eval v+3)≤u.eval v*(w.eval v+3):=Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at full
  have good:=one_row w.up (s.up.plus k) (position a.up w.up k) top.up e old (by rw [dst,wv,tv];omega) (by rw [name_,wv];omega)
  simpa only [distance,tv,wv,name_,dst] using good

#print axioms bytes
#print axioms printed
end Paper7.PermissionExposedPositiveSerializer

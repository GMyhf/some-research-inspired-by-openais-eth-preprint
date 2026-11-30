import Paper7.QuantumCircuitEncoding
import Paper7.AlgebraPermissionExposedInputFile
import Paper7.NativeBinaryFieldNumber

/-! Locate the three fields of every original chronological gate in
the bare circuit file. All true wire registers and the zero unused
register of a single-wire gate are retained. -/
namespace Paper7.QuantumGateBytes
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile NativeBinary CircuitLanguages.Preparation
def tag (g:Gate n):ℕ:=match g with | .single _ a=>singleTag a | .double _ _ _ a=>doubleTag a
def left (g:Gate n):ℕ:=match g with | .single i _=>i.val | .double i _ _ _=>i.val
def right (g:Gate n):ℕ:=match g with | .single ..=>0 | .double _ i _ _=>i.val
theorem fields (g:Gate n):record g=field 4 (tag g)++field n.size (left g)++field n.size (right g):=by cases g <;>rfl
theorem ranges (g:Gate n):tag g<16 ∧ left g<n ∧ right g<n:=by
  cases g with
  | single i a=>exact ⟨by cases a <;>norm_num [tag,singleTag],i.isLt,Nat.zero_lt_of_lt i.isLt⟩
  | double i j ne a=>exact ⟨by cases a <;>norm_num [tag,doubleTag],i.isLt,j.isLt⟩
def start (n j:ℕ):=3*n+1+j*(4+2*n.size)
theorem prefix_length (gs:List (Gate n)):(gs.flatMap record).length=gs.length*(4+2*n.size):=by
  induction gs with | nil=>simp | cons g gs ih=>rw [List.flatMap_cons,List.length_append,record_len,ih,List.length_cons];ring
theorem original (gs:List (Gate n)) (x z:Basis n) (j:Fin gs.length):
    let m:=memory (write gs x z);let s:=start n j.val;let g:=gs[j.val]
    ResidueSlices.number m s 4=tag g ∧ ResidueSlices.number m (s+4) n.size=left g ∧
      ResidueSlices.number m (s+4+n.size) n.size=right g:=by
  let bs:=write gs x z;let m:=memory bs;let g:=gs[j.val]
  let pre:=List.replicate n true++[false]++List.ofFn x++List.ofFn z++(gs.take j.val).flatMap record
  let tail_ :=(gs.drop (j.val+1)).flatMap record
  let A:=field 4 (tag g);let B:=field n.size (left g);let C:=field n.size (right g)
  have len:pre.length=start n j.val:=by
    simp only [pre,List.length_append,List.length_replicate,List.length_singleton,List.length_ofFn,prefix_length,List.length_take,Nat.min_eq_left j.isLt.le,start];omega
  have a:A.length=4:=field_len ..;have b:B.length=n.size:=field_len ..;have c:C.length=n.size:=field_len ..
  have form:bs=pre++A++B++C++tail_:=by
    have separate:gs=gs.take j.val++g::gs.drop (j.val+1):=by rw [←List.drop_eq_getElem_cons j.isLt,List.take_append_drop]
    dsimp only [bs,write,pre];conv_lhs=>arg 2;rw [separate,List.flatMap_append,List.flatMap_cons,fields]
    simp only [List.append_assoc];rfl
  have read (p w t:List Bool) (e:bs=p++w++t):view m p.length w.length=w:=by
    unfold m;rw [e];exact PermissionExposedInputFile.at_slice p w t
  have a0:=read pre A (B++C++tail_) (by rw [form];simp only [List.append_assoc])
  have a1:=read (pre++A) B (C++tail_) (by rw [form];simp only [List.append_assoc])
  have a2:=read (pre++A++B) C tail_ form
  simp only [List.length_append,len,a,b,c] at a0 a1 a2
  obtain ⟨ra,rb,rc⟩:=ranges g
  have nsmall:n<2^n.size:=Nat.size_le.mp le_rfl
  exact ⟨NativeBinaryFieldNumber.exact m _ _ _ ra a0,NativeBinaryFieldNumber.exact m _ _ _ (rb.trans nsmall) a1,
    NativeBinaryFieldNumber.exact m _ _ _ (rc.trans nsmall) a2⟩
#print axioms original
end Paper7.QuantumGateBytes

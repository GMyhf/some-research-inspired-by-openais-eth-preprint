import Paper7.GlobalParityOrdinaryFour
import Paper7.NativeUnaryHeaderBytes

/-! A complete bare randomized input has only the original public word
and four pairs of independent basis words. No field dimensions or
witness clock are included. Every individual trial's source can be
read at a concrete position, also with arbitrary unused random suffix. -/
namespace Paper7.GlobalParityTrialBytes
open GlobalParityOrdinary GlobalParityBinaryTower NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def block {i:ℕ} (r:RawPair i):=List.ofFn r.1++List.ofFn r.2
def stream {i:ℕ} (r:Fin 4→RawPair i):=(List.ofFn (fun j=>block (r j))).flatten
def file (x:Input) {i:ℕ} (r:Fin 4→RawPair i) (extra:List Bool):=
  Fields.unary x.1++Fields.bits x++stream r++extra
def offset (a m j:ℕ):=2*a+1+j*(2*m)
theorem block_length {i:ℕ} (r:RawPair i):(block r).length=2*width i:=by simp [block,two_mul]
theorem prefix_len {i:ℕ} (r:Fin 4→RawPair i) (j:ℕ):
    (((List.ofFn (fun a=>block (r a))).take j).flatten).length=min j 4*(2*width i):=by
  let ls:=List.ofFn (fun a=>block (r a));let pre:=ls.take j
  have eq:(pre.map List.length)=List.replicate pre.length (2*width i):=by
    rw [←List.map_const'];apply List.map_congr_left;intro v hv
    have mem:=List.mem_of_mem_take hv
    obtain ⟨p,rfl⟩:=List.mem_ofFn.mp mem;exact block_length _
  change pre.flatten.length=_;rw [List.length_flatten,eq,List.sum_replicate_nat]
  simp only [pre,ls,List.length_take,List.length_ofFn]
theorem stream_length {i:ℕ} (r:Fin 4→RawPair i):(stream r).length=8*width i:=by
  have t:=prefix_len r 4;rw [List.take_of_length_le (by simp)] at t
  exact t.trans (by norm_num;ring)
theorem layout (x:Input) {i:ℕ} (r:Fin 4→RawPair i) (extra:List Bool) (j:Fin 4):
    let bs:=file x r extra;let m:=memory bs
    bs.length=2*x.1+1+8*width i+extra.length ∧ (∀a,NativeUnaryHeader.headed m a↔a=x.1) ∧
    view m (x.1+1) x.1=Fields.bits x ∧ view m (offset x.1 (width i) j.val) (2*width i)=block (r j):=by
  let a:=x.1;let b:=Fields.bits x;let h:=Fields.unary a;let l:=List.ofFn (fun j=>block (r j))
  have hl:h.length=a+1:=by simp [h,Fields.unary]
  have bl:b.length=a:=List.length_ofFn
  have line:=prefix_len r j.val
  have pre_:((l.take j.val).flatten).length=j.val*(2*width i):=by simpa [l,Nat.min_eq_left j.isLt.le] using line
  have jr:j.val<l.length:=by simp only [l,List.length_ofFn];exact j.isLt
  have cut:l=l.take j.val++l[j.val]::l.drop (j.val+1):=by rw [←List.drop_eq_getElem_cons jr,List.take_append_drop]
  have got:l[j.val]=block (r j):=List.getElem_ofFn ..
  have parts:stream r=(l.take j.val).flatten++block (r j)++(l.drop (j.val+1)).flatten:=by
    change l.flatten=_
    conv_lhs=>rw [cut,List.flatten_append,List.flatten_cons]
    rw [got,List.append_assoc]
  refine ⟨by simp only [file,List.length_append,stream_length];change (Fields.unary a).length+b.length+_+_=_;rw [hl,bl];omega,?_,?_,?_⟩
  · intro k;apply Iff.trans _ (NativeUnaryHeader.unique_ k a (b++stream r++extra))
    simp only [file,Fields.unary,List.append_assoc,List.cons_append,List.nil_append,a,b]
  · have sl:=PermissionExposedInputFile.at_slice h b (stream r++extra)
    simpa only [file,h,b,a,List.append_assoc,hl,bl] using sl
  · let before:=h++b++(l.take j.val).flatten;let after:=(l.drop (j.val+1)).flatten++extra
    have decomp:file x r extra=before++block (r j)++after:=by simp only [file,before,after,h,b,a,parts,List.append_assoc]
    have size:before.length=offset a (width i) j.val:=by simp only [before,List.length_append,hl,bl,pre_,offset];omega
    have piece:=PermissionExposedInputFile.at_slice before (block (r j)) after
    rw [←decomp,size,block_length] at piece;exact piece
#print axioms layout
end Paper7.GlobalParityTrialBytes

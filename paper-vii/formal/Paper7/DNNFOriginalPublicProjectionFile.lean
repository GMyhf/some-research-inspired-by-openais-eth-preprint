import Paper7.DNNFOriginalPublicFileSelection
import Paper7.DNNFOriginalProjectionHeader
import Paper7.WordMultiTapeFamilyWindow

/-! The original binary header is retained in front of the executable
work area. The cutoff includes its high bit, and the prune flag is its
immediate successor. The original formula begins at exactly headSize. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer ProjectionHeader

def preCut (a av w total : ℕ):Tape:=
  (List.replicate a true++[false])++(List.replicate av true++[false])++(List.replicate w true++[false])++digits (a+1) total
def cutStart (a av w : ℕ):=2*a+av+w+4
def headSize (a av w : ℕ):=3*a+av+w+6

theorem pre_size (a av w total : ℕ):(preCut a av w total).length=cutStart a av w:=by
  simp [preCut,cutStart,digits];omega

theorem split_header (m n w : ℕ) (b : Bool) (ys : Tape):
    put ⟨m,n,w,b⟩ ys=preCut (addressWidth (m+n)) (addressWidth m) w (m+n)++
      (digits (addressWidth (m+n)+1) m++[b])++ys:=by
  simp only [put,unary_list,←digits_low,preCut,List.append_assoc,List.cons_append,List.nil_append]

theorem input_index (xs : Tape) (i : ℕ) (hi:i<xs.length):input xs i=xs[i]:=by
  simp [input,Flat.external,hi]

theorem append_input (head body : Tape) (i : ℕ):input (head++body) (head.length+i:ℕ)=input body i:=by
  by_cases h:i<body.length
  · rw [input_index _ _ (by simp;omega),input_index body i h,List.getElem_append_right (by omega)]
    simp
  · rw [past _ _ (by simp;omega),past _ _ (by omega)]

theorem body_input (m n w : ℕ) (b : Bool) (ys : Tape) (i : ℕ):
    input (put ⟨m,n,w,b⟩ ys) (headSize (addressWidth (m+n)) (addressWidth m) w+i:ℕ)=input ys i:=by
  let a:=addressWidth (m+n)
  let av:=addressWidth m
  let h:=preCut a av w (m+n)++(digits (a+1) m++[b])
  have len:h.length=headSize a av w:=by simp [h,pre_size,cutStart,headSize,digits];omega
  rw [split_header,←len];exact append_input h ys i

theorem cut_input (m n w : ℕ) (b : Bool) (ys : Tape) (j : ℕ) (hj:j<addressWidth (m+n)+1):
    input (put ⟨m,n,w,b⟩ ys) (cutStart (addressWidth (m+n)) (addressWidth m) w+j:ℕ)=m.testBit j:=by
  let a:=addressWidth (m+n)
  rw [split_header,List.append_assoc,←pre_size _ _ _ (m+n),append_input,List.append_assoc]
  have low:j<(digits (a+1) m).length:=by simpa only [digits,List.length_ofFn] using hj
  change input (digits (a+1) m++([b]++ys)) j=_
  rw [input_index _ _ (by rw [List.length_append];omega),List.getElem_append_left low]
  exact List.getElem_ofFn _

theorem mode_input (m n w : ℕ) (b : Bool) (ys : Tape):
    input (put ⟨m,n,w,b⟩ ys) (cutStart (addressWidth (m+n)) (addressWidth m) w+(addressWidth (m+n)+1):ℕ)=b:=by
  let a:=addressWidth (m+n)
  rw [split_header,List.append_assoc,←pre_size _ _ _ (m+n),append_input,List.append_assoc]
  have len:(digits (a+1) m).length=a+1:=by simp [digits]
  have h:=append_input (digits (a+1) m) ([b]++ys) 0
  rw [len,Nat.add_zero] at h
  exact h.trans (input_index _ _ (by simp))

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output.mode_input

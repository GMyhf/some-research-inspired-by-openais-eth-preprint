import Paper7.CircuitOracleWitnessAddressFile
import Paper7.CircuitOracleWitnessGateBytes
import Paper7.CircuitOracleWitnessGreedy

namespace Paper7.CircuitLanguages.Relativized.WitnessShape
open Gates WitnessSearch CircuitEncoding.Code

def wide (c : Circuit w):=CircuitEncoding.Code.width w c.gates+1
def span (c : Circuit w):=7+2*wide c
def size_ (c : Circuit w):=(File.write (restricted c (fun _=>none))).length+1
def preamble (c : Circuit w):Word:=[true]++Fields.unary (size_ c)++[false]++Counter.MarkScan.header (wide c) w (w+2*c.gates+2)
def suffix_ (e : ℕ→ℕ) (c : Circuit w):Word:=middle (wide c) c++field (wide c) w++
  List.replicate (((size_ c+2)^2*2^(e w))-(2*size_ c+2)) false
def record_ (c : Circuit w) (i : Fin w) (m : Option Bool):=testBytes (wide c) w i.val m
def switches (c : Circuit w) (s : Word):=(List.finRange w).flatMap (fun i=>record_ c i (controls s i))

theorem flat_width {α β : Type} (xs : List α) (f : α→List β) (R : ℕ) (ok:∀i∈xs,(f i).length=R):
    (xs.flatMap f).length=xs.length*R:=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    rw [List.flatMap_cons,List.length_append,ok a (List.mem_cons_self ..),ih (fun i h=>ok i (List.mem_cons_of_mem _ h)),List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem payload_size (c : Circuit w) (m : Fin w→Option Bool):(File.write (restricted c m)).length+1=size_ c:=by
  unfold size_
  rw [WitnessSearch.file,WitnessSearch.file]
  simp only [List.length_append]
  have H (m' : Fin w→Option Bool):((List.finRange w).flatMap (fun i=>testBytes (CircuitEncoding.Code.width w c.gates+1) w i.val (m' i))).length = (List.finRange w).length*span c:=
    flat_width _ _ _ (fun i _=>test_size (wide c) w i.val (m' i))
  rw [H m,H (fun _=>none)]

theorem normalized (c : Circuit w) (m : Fin w→Option Bool):w≤(File.write (restricted c m)).length:=
  (show w≤(restricted c m).gates by rw [gates];omega).trans (File.count_fit _)

theorem actual (e : ℕ→ℕ) (c : Circuit w) (s : Word):
    WitnessSearch.address e c s=preamble c++(switches c s++suffix_ e c):=by
  let I:CircuitScheme.Item:=⟨w,restricted c (controls s),none⟩
  have W:CircuitScheme.width I.word=w:=by simp [CircuitScheme.width,CircuitScheme.load_item I (normalized c _),I]
  have bytes:I.word=false::File.write (restricted c (controls s)):=rfl
  have length_:I.word.length=size_ c:=by rw [bytes,List.length_cons,payload_size]
  change derived (CircuitScheme.pad e) I.word=_
  rw [derived,header,CircuitScheme.pad,W,length_,bytes,WitnessSearch.file]
  simp only [preamble,switches,record_,suffix_,wide,Counter.MarkScan.header,List.append_assoc,List.cons_append,List.nil_append]

theorem prefix_length (c : Circuit w):(preamble c).length=size_ c+4+3*wide c:=by
  simp only [preamble,Counter.MarkScan.header,Fields.unary,List.length_append,List.length_replicate,List.length_singleton,field_length]
  omega

theorem size_positive (c : Circuit w):0<size_ c:=Nat.succ_pos _
theorem switch_length (c : Circuit w) (s : Word):(switches c s).length=w*span c:=by
  exact (flat_width (List.finRange w) (fun i=>record_ c i (controls s i)) (span c) (fun i _=>test_size ..)).trans (congrArg (· * span c) List.length_finRange)

theorem total_length (e : ℕ→ℕ) (c : Circuit w) (s : Word):(WitnessSearch.address e c s).length=(size_ c+2)^2*2^(e w):=by
  have ans:=WitnessAddressFile.number e (restricted c (controls s)) (normalized c _)
  change (WitnessSearch.address e c s).length=_ at ans
  rw [←payload_size c (controls s)]
  exact ans

end Paper7.CircuitLanguages.Relativized.WitnessShape
#print axioms Paper7.CircuitLanguages.Relativized.WitnessShape.actual

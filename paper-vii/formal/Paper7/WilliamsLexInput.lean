import Paper7.WilliamsLexEvidence
import Paper7.WilliamsCertificateWitness

noncomputable section
namespace Paper7.WilliamsLex.InputFile
open WilliamsHierarchy WilliamsTableau WilliamsCertificate NativeDfsControl NativeDfsControl.Files
open MainUniform MainUniform.Numbers ReductionLanguages
variable (p:WilliamsHierarchy.Program) (A:ℕ)
def bias:=2*A+3+lanes p
def recover (k:ℕ):ℕ:=(k-bias p A)/(2*A+1)
theorem recover_le (k:ℕ):recover p A k≤k:=(Nat.div_le_self ..).trans (Nat.sub_le ..)
theorem position (n:ℕ):n+witnessWidth p A n=(2*A+1)*n+bias p A:=by
  unfold witnessWidth addrWidth bias;ring
theorem original_length (n:ℕ):recover p A (n+witnessWidth p A n)=n:=by
  rw [position,recover,Nat.add_sub_cancel,Nat.mul_div_cancel_left n (Nat.succ_pos _)]
def original (w:Files.Word):Files.Word:=w.take (recover p A w.length)
def tail_ (w:Files.Word):Files.Word:=w.drop (recover p A w.length)
def width (w:Files.Word):ℕ:=witnessWidth p A (original p A w).length
def addr (w:Files.Word):Files.Word:=if (tail_ p A w).length=width p A w then tail_ p A w else tally (width p A w)
theorem addr_len (w:Files.Word):(addr p A w).length=width p A w:=by unfold addr;split <;>simp_all only [tally,List.length_replicate]
def address (w:Files.Word) (j:Fin (width p A w)):Bool:=(addr p A w)[j.val]'(by rw [addr_len];exact j.isLt)
theorem word (w:Files.Word):List.ofFn (address p A w)=addr p A w:=by
  apply List.ext_getElem (by rw [List.length_ofFn,addr_len]);intro j _ _;rw [List.getElem_ofFn];rfl
theorem recovered:N (id:Files.Word→Files.Word) (fun w=>recover p A w.length):=
  quot (minus (copy id).length_.computes (const id (bias p A))) (const id (2*A+1)) (fun _=>Nat.succ_pos _)
theorem split_:Computes (id:Files.Word→Files.Word) (fun w=>Files.pair (original p A w) (tail_ p A w)):=
  split_file (recovered p A) (copy id).computes
theorem exponent_:N (id:Files.Word→Files.Word) (fun w=>A*((original p A w).length+1)):=
  mul (const id A) (plus (NativeValueOracle.Capped.totalize (split_ p A).first).length_.computes (const id 1))
theorem width_:N (id:Files.Word→Files.Word) (width p A):=
  plus (plus (exponent_ p A) (const id 1)) (plus (plus (exponent_ p A) (const id 2)) (const id (lanes p)))
theorem addr_file:Computes (id:Files.Word→Files.Word) (fun w=>List.ofFn (address p A w)):=by
  let data_ := (split_ p A).second
  have len: N (id:Files.Word→Files.Word) (fun w=>(tail_ p A w).length):=(NativeValueOracle.Capped.totalize data_).length_.computes
  apply (Loops.choose (equals len (width_ p A)) data_ (width_ p A)).congr;intro w
  rw [word];simp [addr]
theorem on_instance (x:Files.Word) (y:Fin (witnessWidth p A x.length)→Bool):
    original p A (x++List.ofFn y)=x ∧ addr p A (x++List.ofFn y)=List.ofFn y:=by
  let u:=x++List.ofFn y
  have size:(x++List.ofFn y).length=x.length+witnessWidth p A x.length:=by simp
  have l:recover p A u.length=x.length:=by rw [show u.length=x.length+witnessWidth p A x.length from size,original_length]
  have a:original p A u=x:=by simpa only [original,l] using List.take_left (l₁:=x) (l₂:=List.ofFn y)
  have b:tail_ p A u=List.ofFn y:=by change List.drop (recover p A u.length) (x++List.ofFn y)=_;rw [l,List.drop_left]
  refine ⟨a,?_⟩;change addr p A u=_;rw [addr,b,width,a,List.length_ofFn,if_pos rfl]
end Paper7.WilliamsLex.InputFile
#print axioms Paper7.WilliamsLex.InputFile.on_instance
#print axioms Paper7.WilliamsLex.InputFile.addr_file

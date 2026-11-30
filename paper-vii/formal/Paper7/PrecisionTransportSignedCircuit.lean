import Paper7.PrecisionTransportConstantLiterals

/-! Full chronological programs may place arbitrary signed binary
integers between shared arithmetic gates. Equal public block lengths
give a single explicit translation for every earlier operand,
including the unexpanded bank of input literals. -/
noncomputable section
namespace Paper7.NativeValueOracle.IntegerFiles.Signed
open NativeBoolean
inductive Gate
  | literal (neg:Bool) (magnitude:List Bool)
  | binary (kind:Kind) (first second:ℕ)
def Gate.value (s:ℕ→ℤ):Gate→ℤ
  | .literal neg bits=>if neg then -(Literals.numerals bits 0:ℤ) else (Literals.numerals bits 0:ℤ)
  | .binary kind a b=>(kind.make a b).value s
def next (s:ℕ→ℤ) (g:Gate):ℕ→ℤ
  | 0=>g.value s
  | j+1=>s j
def evaluate (gs:List Gate) (s:ℕ→ℤ):ℕ→ℤ:=gs.foldl next s
def stride (B:ℕ):=3*B+3
def addr (K s i:ℕ):=K*min s i+(i-s)
theorem origin (K i:ℕ):addr K 0 i=i:=by simp [addr]
theorem previous (K s i:ℕ):addr K (s+1) (i+1)=K+addr K s i:=by
  simp only [addr,Nat.succ_min_succ,Nat.succ_sub_succ_eq_sub,Nat.mul_succ];omega
theorem recent (K s:ℕ):addr K s 0=0:=by simp [addr]
def block (B s:ℕ):Gate→List Op
  | .literal neg bits=>List.replicate (stride B-(3*bits.length+3)) (.constant false)++Literals.code neg bits
  | .binary k a b=>
    let d:=stride B-1
    List.replicate d (.constant false)++[k.make (d+addr (stride B) s a) (d+addr (stride B) s b)]
def Fits (B:ℕ):Gate→Prop
  | .literal _ bits=>bits.length≤B
  | .binary ..=>True
theorem block_length (B s:ℕ) (g:Gate) (h:Fits B g):(block B s g).length=stride B:=by
  cases g with
  | literal neg bits=>
    change bits.length≤B at h
    rw [block,List.length_append,List.length_replicate,Literals.gates]
    exact Nat.sub_add_cancel (by unfold stride;omega)
  | binary k a b=>
    simp only [block,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    unfold stride;omega
theorem output (B s:ℕ) (g:Gate) (lo hi:ℕ→ℤ) (matched:∀i,hi (addr (stride B) s i)=lo i):
    NativeBoolean.run (block B s g) hi 0=g.value lo:=by
  cases g with
  | literal neg bs=>rw [block,run_append,Literals.signed];rfl
  | binary k a b=>
    let d:=stride B-1;let prefix_:List Op:=List.replicate d (.constant false)
    have old (i:ℕ):NativeBoolean.run prefix_ hi (d+addr (stride B) s i)=lo i:=by
      have h:=old_value prefix_ hi (addr (stride B) s i)
      rw [show prefix_.length=d from List.length_replicate] at h
      exact h.trans (matched i)
    rw [block,run_append]
    cases k with
    | add=>change NativeBoolean.run prefix_ hi (d+addr (stride B) s a)+NativeBoolean.run prefix_ hi (d+addr (stride B) s b)=lo a+lo b
           rw [old,old]
    | sub=>change NativeBoolean.run prefix_ hi (d+addr (stride B) s a)-NativeBoolean.run prefix_ hi (d+addr (stride B) s b)=lo a-lo b
           rw [old,old]
    | mul=>change NativeBoolean.run prefix_ hi (d+addr (stride B) s a)*NativeBoolean.run prefix_ hi (d+addr (stride B) s b)=lo a*lo b
           rw [old,old]
theorem matched_step (B s:ℕ) (g:Gate) (h:Fits B g) (lo hi:ℕ→ℤ) (matched:∀i,hi (addr (stride B) s i)=lo i):
    ∀i,NativeBoolean.run (block B s g) hi (addr (stride B) (s+1) i)=next lo g i:=by
  intro i;cases i with
  | zero=>rw [recent];exact output B s g lo hi matched
  | succ i=>rw [previous,←block_length B s g h,old_value,block_length B s g h];exact matched i
def compile (B s:ℕ):List Gate→List Op
  | []=>[]
  | g::gs=>block B s g++compile B (s+1) gs
theorem shared (B s:ℕ) (gs:List Gate) (h:∀g∈gs,Fits B g) (lo hi:ℕ→ℤ) (matched:∀i,hi (addr (stride B) s i)=lo i):
    ∀i,NativeBoolean.run (compile B s gs) hi (addr (stride B) (s+gs.length) i)=evaluate gs lo i:=by
  induction gs generalizing s lo hi with
  | nil=>intro i;exact matched i
  | cons g gs ih=>
    intro i;rw [compile,run_append,List.length_cons,show s+(gs.length+1)=s+1+gs.length from by omega]
    exact ih (s+1) (fun g' hg'=>h _ (List.mem_cons_of_mem _ hg')) (next lo g) _
      (matched_step B s g (h g List.mem_cons_self) lo hi matched) i
theorem same_integer (B:ℕ) (gs:List Gate) (h:∀g∈gs,Fits B g) (inputs:ℕ→ℤ):
    NativeBoolean.run (compile B 0 gs) inputs 0=evaluate gs inputs 0:=by
  simpa only [recent] using shared B 0 gs h inputs inputs (fun i=>congrArg inputs (origin _ i)) 0
end Paper7.NativeValueOracle.IntegerFiles.Signed
#print axioms Paper7.NativeValueOracle.IntegerFiles.Signed.same_integer

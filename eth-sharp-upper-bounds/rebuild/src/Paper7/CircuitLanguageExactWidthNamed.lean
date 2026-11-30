import Paper7.CircuitLanguageCountBooleanDAG
import Paper7.CircuitEncodingFile

/-! Lower the actual one-bit arithmetic DAG to the original named-input,
fixed-width C1 syntax. Eighteen fan-out slots per input and the anchor
are records, not additional freely assigned bits. -/
namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
open SharedCircuit NativeBoolean
abbrev Program_ (w g : ℕ):=Program (CircuitEncoding.Op (Fin w)) g
abbrev Frame (w : ℕ):=(g : ℕ)×Program_ w g
def base (w : ℕ):=18*(w+1)
def source (w j : ℕ):Option (Fin w):=(inputPorts w)[(base w-1-j)/18]?
def seedGate (w j : ℕ):CircuitEncoding.Op (Fin w) j:=match source w j with
  | none=>.constant false | some i=>.unary id (.inl i)
def seed (w : ℕ):(n : ℕ)→Program_ w n | 0=>.empty | n+1=>.push (seed w n) (seedGate w n)
def start (w : ℕ):Frame w:=⟨base w,seed w (base w)⟩

theorem seed_value (w n : ℕ) (x : Fin w→Bool) (i : Fin n):
    (seed w n).run (CircuitEncoding.Op.value x) i=(source w (n-1-i.val)).elim false x:=by
  induction n with
  | zero=>exact i.elim0
  | succ n ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · change (seedGate w n).apply _=(source w (n+1-1-0)).elim false x
      rw [show n+1-1-0=n by omega]
      unfold seedGate;cases source w n <;>rfl
    · change (seed w n).run _ j=(source w (n+1-1-(j.val+1))).elim false x
      rw [ih,show n+1-1-(j.val+1)=n-1-j.val by omega]

def matches_ (p : Frame w) (x : Fin w→Bool) (s : ℕ→Bool):Prop:=∀i : Fin p.1,p.2.run (CircuitEncoding.Op.value x) i=s i.val
theorem initialized (w : ℕ) (x : Fin w→Bool):matches_ (start w) x (BooleanDAG.inputs w x):=by
  change ∀i : Fin (base w),(seed w (base w)).run (CircuitEncoding.Op.value x) i=BooleanDAG.inputs w x i.val
  intro i
  rw [seed_value w (base w) x i]
  unfold source BooleanDAG.inputs
  rw [show base w-1-(base w-1-i.val)=i.val from by have h:i.val<base w:=i.isLt;omega]

def routed (f : Bool→Bool→Bool) (a b : ℕ) (w j : ℕ):CircuitEncoding.Op (Fin w) j:=
  if h:a<j ∧ b<j then .binary f (.inr ⟨a,h.1⟩) (.inr ⟨b,h.2⟩) else .constant false
def gate (w j : ℕ):NativeBoolean.Op→CircuitEncoding.Op (Fin w) j
  | .constant b=>.constant b | .add a b | .sub a b=>routed xor a b w j | .mul a b=>routed (· && ·) a b w j
def push_ (p : Frame w) (o : NativeBoolean.Op):Frame w:=⟨p.1+1,.push p.2 (gate w p.1 o)⟩
theorem local_value (p : Frame w) (o : NativeBoolean.Op) (s : ℕ→Bool) (x : Fin w→Bool)
    (prior:matches_ p x s) (legal_:o.Within p.1):
    (gate w p.1 o).apply (CircuitEncoding.env p.2 x)=BooleanDAG.operation s o:=by
  cases o with
  | constant b=>rfl
  | add a b=>change a<p.1 ∧ b<p.1 at legal_
             simp only [gate,routed,dif_pos legal_,CircuitEncoding.Op.apply,CircuitEncoding.env,Sum.elim_inr,
      BooleanDAG.operation,prior ⟨a,legal_.1⟩,prior ⟨b,legal_.2⟩]
  | sub a b=>change a<p.1 ∧ b<p.1 at legal_
             simp only [gate,routed,dif_pos legal_,CircuitEncoding.Op.apply,CircuitEncoding.env,Sum.elim_inr,
      BooleanDAG.operation,prior ⟨a,legal_.1⟩,prior ⟨b,legal_.2⟩]
  | mul a b=>change a<p.1 ∧ b<p.1 at legal_
             simp only [gate,routed,dif_pos legal_,CircuitEncoding.Op.apply,CircuitEncoding.env,Sum.elim_inr,
      BooleanDAG.operation,prior ⟨a,legal_.1⟩,prior ⟨b,legal_.2⟩]

theorem advanced (p : Frame w) (o : NativeBoolean.Op) (s : ℕ→Bool) (x : Fin w→Bool) (h:matches_ p x s) (safe:o.Within p.1):
    matches_ (push_ p o) x (BooleanDAG.step s o):=by intro i;exact Fin.cases (local_value p o s x h safe) (fun j=>h j) i

theorem tail_valid (b : ℕ) (o : NativeBoolean.Op) (os : List NativeBoolean.Op) (v:Valid b (o::os)):
    o.Within b ∧ Valid (b+1) os:=by
  refine ⟨by simpa only [List.get_eq_getElem,List.getElem_cons_zero,Nat.add_zero] using v ⟨0,by simp⟩,?_⟩
  intro i
  have h:=v ⟨i.val+1,by simp only [List.length_cons];omega⟩
  simpa only [List.get_eq_getElem,List.getElem_cons_succ,Nat.add_right_comm b 1] using h

theorem folded (ps : List NativeBoolean.Op) (p : Frame w) (s : ℕ→Bool) (x : Fin w→Bool)
    (old:matches_ p x s) (ok:Valid p.1 ps):matches_ (ps.foldl push_ p) x (ps.foldl BooleanDAG.step s):=by
  induction ps generalizing p s with
  | nil=>exact old
  | cons o os ih=>have h:=tail_valid p.1 o os ok;exact ih (push_ p o) _ (advanced p o s x old h.1) h.2

theorem count_ (os : List NativeBoolean.Op) (p : Frame w):(os.foldl push_ p).1=p.1+os.length:=by
  induction os generalizing p with
  | nil=>simp
  | cons o os ih=>rw [List.foldl_cons,ih];change p.1+1+os.length=p.1+(os.length+1);omega

def lowered (w : ℕ) (os : List NativeBoolean.Op):CircuitEncoding.Circuit (Fin w):=
  let p:=os.foldl push_ (start w)
  ⟨p.1,p.2,.inr ⟨0,by change 0<(os.foldl push_ (start w)).1;rw [count_];change 0<18*(w+1)+os.length;omega⟩⟩
theorem meaning (w : ℕ) (os : List NativeBoolean.Op) (x : Fin w→Bool) (ok:Valid (base w) os):
    (lowered w os).eval x=BooleanDAG.eval w os x:=by
  exact folded os (start w) (BooleanDAG.inputs w x) x (initialized w x) ok ⟨0,by rw [count_];change 0<18*(w+1)+os.length;omega⟩
theorem dimensions (w : ℕ) (os : List NativeBoolean.Op):(lowered w os).gates=18*(w+1)+os.length:=count_ os (start w)

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named.meaning

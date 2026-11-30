import Paper7.CircuitLanguageExactWidthNamed

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
open CircuitEncoding.Code NativeBoolean

def literalBytes (B : ℕ) (b : Bool):=put B (CircuitEncoding.Op.constant (I:=Fin 0) (n:=0) b)
def wireBytes (B w : ℕ) (f : Bool→Bool→Bool) (a b : ℕ):=
  [true,false,f false false,f false true,f true false,f true true]++field B (w+a)++field B (w+b)
def bytes_ (B w : ℕ):NativeBoolean.Op→List Bool
  | .constant b=>literalBytes B b | .add a b | .sub a b=>wireBytes B w xor a b | .mul a b=>wireBytes B w (· && ·) a b
def primaryBytes (B w j : ℕ):List Bool:=match source w j with
  | some i=>[false,true,false,true,false,false]++field B i.val++field B 0 | none=>literalBytes B false

theorem rec_bytes (B w g : ℕ) (o : NativeBoolean.Op) (legal_:o.Within g):put B (gate w g o)=bytes_ B w o:=by
  cases o with
  | constant b=>rfl
  | add a b=>change a<g ∧ b<g at legal_
             simp only [gate,routed,dif_pos legal_];rfl
  | sub a b=>change a<g ∧ b<g at legal_
             simp only [gate,routed,dif_pos legal_];rfl
  | mul a b=>change a<g ∧ b<g at legal_
             simp only [gate,routed,dif_pos legal_];rfl
theorem seed_bytes (B w g : ℕ):put B (seedGate w g)=primaryBytes B w g:=by
  unfold seedGate primaryBytes;cases source w g <;>rfl

theorem bank_file (B w g : ℕ):block B (seed w g)=(List.range g).reverse.flatMap (primaryBytes B w):=by
  induction g with
  | zero=>rfl
  | succ n ih=>rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,List.flatMap_cons]
               change put B (seedGate w n)++block B (seed w n)=_;rw [seed_bytes,ih]

theorem stack_file (B : ℕ) (os : List NativeBoolean.Op) (p : Frame w) (safe:Valid p.1 os):
    block B (os.foldl push_ p).2=os.reverse.flatMap (bytes_ B w)++block B p.2:=by
  induction os generalizing p with
  | nil=>rfl
  | cons o os ih=>
    have t:=tail_valid p.1 o os safe
    simp only [List.foldl_cons,List.reverse_cons,List.flatMap_append,List.flatMap_singleton]
    rw [ih (push_ p o) t.2]
    change _++(put B (gate w p.1 o)++block B p.2)=_
    rw [rec_bytes B w p.1 o t.1,List.append_assoc]

def layout (w : ℕ) (os : List NativeBoolean.Op):List Bool:=
  let g:=base w+os.length
  let B:=width w g
  Fields.unary B++field B w++field B g++os.reverse.flatMap (bytes_ B w)++
    (List.range (base w)).reverse.flatMap (primaryBytes B w)++field B w

theorem canonical_file (w : ℕ) (os : List NativeBoolean.Op) (valid:Valid (base w) os):
    write (lowered w os)=layout w os:=by
  let B:=width w (base w+os.length)
  have eq:(lowered w os).gates=base w+os.length:=dimensions w os
  have seq:=stack_file B os (start w) valid
  change block B (lowered w os).table=os.reverse.flatMap (bytes_ B w)++block B (seed w (base w)) at seq
  rw [bank_file] at seq
  have W:width w (lowered w os).gates=B:=congrArg (width w) eq
  have g:field B (lowered w os).gates=field B (base w+os.length):=congrArg (field B) eq
  unfold write;dsimp only;rw [W,g];change (((List.replicate B true++[false]++field B w)++field B (base w+os.length))++block B (lowered w os).table)++field B (w+0)=_
  rw [seq,Nat.add_zero]
  simp only [layout,Fields.unary,B,List.append_assoc]

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named.canonical_file

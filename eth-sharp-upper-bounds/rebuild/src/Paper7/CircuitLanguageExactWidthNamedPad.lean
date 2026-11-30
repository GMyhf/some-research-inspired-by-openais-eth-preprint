import Paper7.CircuitLanguageExactWidthNamedBytes

/-! Put dummy gates strictly before the real input bank. The resulting
canonical header depends only on the input count and raw binary file
length. No gate count, accepting assignment, or auxiliary input is
supplied to the physical converter. -/
namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
open SharedCircuit CircuitEncoding CircuitEncoding.Code NativeBoolean

def zeros (w : ℕ):(h : ℕ)→Program_ w h | 0=>.empty | n+1=>.push (zeros w n) (.constant false)
def embed (h : ℕ):Wire (Fin w) g→Wire (Fin w) (h+g):=Sum.map id (fun j=>⟨j.val,j.isLt.trans_le (Nat.le_add_left ..)⟩)
def pad (h : ℕ):{g : ℕ}→Program_ w g→Program_ w (h+g)
  | _,.empty=>zeros w h
  | _,.push p o=>.push (pad h p) (o.rename (embed h))

theorem pad_run (h : ℕ) (p : Program_ w g) (x : Fin w→Bool) (i : Fin g):
    (pad h p).run (CircuitEncoding.Op.value x) ⟨i.val,i.isLt.trans_le (Nat.le_add_left ..)⟩=p.run (CircuitEncoding.Op.value x) i:=by
  induction p with
  | empty=>exact i.elim0
  | @push n p o ih=>
    refine Fin.cases ?_ (fun j=>ih j) i
    change (o.rename (embed h)).apply (CircuitEncoding.env (pad h p) x)=o.apply (CircuitEncoding.env p x)
    rw [CircuitEncoding.Op.renamed];apply CircuitEncoding.Op.congr
    intro t _;cases t with | inl j=>rfl | inr j=>exact ih j

theorem offset (h : ℕ) (t : Wire (Fin w) g):address (embed h t)=address t:=by cases t <;>rfl
theorem pad_put (h B : ℕ) (o : CircuitEncoding.Op (Fin w) g):put B (o.rename (embed h))=put B o:=by
  cases o <;>simp only [CircuitEncoding.Op.rename,put,offset]
theorem blank_file (B w h : ℕ):block B (zeros w h)=(List.replicate h (literalBytes B false)).flatten:=by
  induction h with | zero=>rfl | succ h ih=>rw [List.replicate_succ,List.flatten_cons];change _++block B (zeros w h)=_;rw [ih];rfl
theorem pad_file (B h : ℕ) (p : Program_ w g):
    block B (pad h p)=block B p++(List.replicate h (literalBytes B false)).flatten:=by
  induction p with
  | empty=>exact blank_file B w h
  | push p o ih=>simp only [pad,block,pad_put,ih,List.append_assoc]

def fileLength (D : Description):=(BinaryCode.query D).1
theorem record_nonempty (o : NativeBoolean.Op):0<(NativeBoolean.record o).length:=by
  cases o <;>simp [NativeBoolean.record,binaryRecord]
theorem body_small (D : Description):D.body.length≤fileLength D:=by
  have le (xs : List NativeBoolean.Op):xs.length≤(file xs).length:=by
    induction xs with
    | nil=>rfl
    | cons o os ih=>have h:=record_nonempty o;change os.length+1≤(NativeBoolean.record o++file os).length;rw [List.length_append];omega
  have b:=le D.body;change D.body.length≤D.write.length*7
  rw [Description.write,List.length_append];omega
def extra (D : Description):=fileLength D-D.body.length
def expanded (D : Description):CircuitEncoding.Circuit (Fin D.inputs):=
  let c:=lowered D.inputs D.body
  ⟨extra D+c.gates,pad (extra D) c.table,embed (extra D) c.output⟩

theorem expanded_gates (D : Description):(expanded D).gates=fileLength D+base D.inputs:=by
  change extra D+(lowered D.inputs D.body).gates=_
  rw [dimensions];unfold base extra;have h:=body_small D;omega
theorem expanded_value (D : Description) (x : Fin D.inputs→Bool) (ok:Valid (base D.inputs) D.body):
    (expanded D).eval x=BooleanDAG.eval D.inputs D.body x:=by
  have h:=meaning D.inputs D.body x ok
  apply Eq.trans _ h
  exact pad_run (extra D) (lowered D.inputs D.body).table x ⟨0,by rw [dimensions];omega⟩

def expandedBytes (D : Description):List Bool:=
  let n:=D.inputs
  let g:=fileLength D+base n
  let B:=width n g
  Fields.unary B++field B n++field B g++D.body.reverse.flatMap (bytes_ B n)++
    (List.range (base n)).reverse.flatMap (primaryBytes B n)++
    (List.replicate (extra D) (literalBytes B false)).flatten++field B n

theorem expanded_file (D : Description) (v:Valid (base D.inputs) D.body):
    write (expanded D)=expandedBytes D:=by
  let w:=D.inputs
  let B:=width w (fileLength D+base w)
  have s:=stack_file B D.body (start w) v
  change block B (lowered w D.body).table=_++block B (seed w (base w)) at s
  rw [bank_file] at s
  have W:width D.inputs (expanded D).gates=B:=congrArg (width D.inputs) (expanded_gates D)
  have G:field B (expanded D).gates=field B (fileLength D+base w):=congrArg (field B) (expanded_gates D)
  unfold write;dsimp only;rw [W,G]
  change _++block B (pad (extra D) (lowered w D.body).table)++field B (w+0)=_
  rw [pad_file,s,Nat.add_zero]
  simp only [expandedBytes,Fields.unary,List.append_assoc,B,w]

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named.expanded_value
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named.expanded_file

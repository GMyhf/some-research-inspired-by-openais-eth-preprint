import Paper7.DNNFOriginalPublicPostorder

/-! Instruction-level proof of the public prefix-tree parser. Pushing a
branch consumes a separate head move and write. Completing a right
subtree clears the physical marker before emitting its parent. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree
open WordSimulation.MultiTape

def write (old : ℤ→X) (h : ℤ) (val : Option X) := val.elim old (Function.update old h)

theorem snoc_eq (bs : List Bool) (b : Bool) :
    bitsAt (bs++[b])=Function.update (bitsAt bs) (bs.length:ℤ) b := by
  funext z
  simp only [bits_snoc,Function.update_apply]

structure Sound (s t : State) (r : Effects) : Prop where
  mode : t.mode=r.mode
  source : t.pc=s.pc+displacement (signal r.consume)
  cursor : head t=head s+displacement r.dir
  output : (t.out.length:ℤ)=s.out.length+displacement (signal r.emit.isSome)
  stack : bank t.stack=write (bank s.stack) (head s) r.mark
  stream : bitsAt t.out=write (bitsAt s.out) s.out.length r.emit

theorem local_sound (s : State) (bit : Bool) :
    Sound s (next s bit) (effects s.mode bit (bank s.stack (head s))) := by
  obtain ⟨m,p,ss,ys⟩:=s
  cases m with
  | scan=>
    cases bit <;> constructor <;> simp [next,effects,head,signal,displacement,write,snoc_eq]
  | push=>
    constructor <;> simp [next,effects,head,signal,displacement,write,bank]
  | stop=>
    constructor <;> simp [next,effects,head,signal,displacement,write]
  | close=>
    cases ss with
    | nil=>constructor <;> simp [next,effects,head,signal,displacement,write,bank]
    | cons side ss=>
      have top (a : Bool) : bank (a::ss) ((ss.length:ℤ)+1)=some a:=by simpa using bank_last a ss
      have pop (a : Bool) : Function.update (bank (a::ss)) ((ss.length:ℤ)+1) none=bank ss:=by simpa using bank_pop a ss
      have flip (a b : Bool) : Function.update (bank (a::ss)) ((ss.length:ℤ)+1) (some b)=bank (b::ss):=by simpa using bank_flip a b ss
      cases side <;> constructor <;> simp [next,effects,head,signal,displacement,write,top,pop,flip,snoc_eq]

theorem memory_one (old : ℤ→X) (h z : ℤ) (f : X→T→Y) (u : Option X) (j : T) :
    (if z=h then u.elim (f (old h)) f j else f (old z) j)=f (write old h u z) j := by
  cases u <;> by_cases eq : z=h <;> simp [write,eq]

theorem one (f : ℤ→Bool) (s : State) :
    step machine (logical f s)=logical f (next s (f s.pc)) := by
  let C:=logical f s
  let t:=next s (f s.pc)
  let r:=effects s.mode (f s.pc) (bank s.stack (head s))
  have sound : Sound s t r:=local_sound s _
  have table : machine.table[code (read C)]=some (command (read C)) := by
    change (Vector.ofFn _)[(code (read C)).val]=_
    rw [Vector.getElem_ofFn,decode_code]
  change applyAction ((machine.table[code (read C)]).getD _) C=_
  rw [table]
  simp only [Option.getD_some,command,show reads (read C)=r from reads_at f s]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨congrArg marks sound.mode.symm,?_,?_⟩
  · funext i
    fin_cases i
    · exact sound.source.symm
    · exact sound.cursor.symm
    · exact sound.output.symm
  · funext i z j
    fin_cases i
    · change (if z=s.pc then digit (f s.pc) j else digit (f z) j)=digit (f z) j
      by_cases e : z=s.pc <;> simp [e]
    · change (if z=head s then r.mark.elim (slot (bank s.stack (head s))) slot j else slot (bank s.stack z) j)=slot (bank t.stack z) j
      rw [sound.stack]
      exact memory_one (bank s.stack) (head s) z slot r.mark j
    · change (if z=(s.out.length:ℤ) then r.emit.elim (digit (bitsAt s.out s.out.length)) digit j else digit (bitsAt s.out z) j)=digit (bitsAt t.out z) j
      rw [sound.stream]
      exact memory_one (bitsAt s.out) s.out.length z digit r.emit j

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.one

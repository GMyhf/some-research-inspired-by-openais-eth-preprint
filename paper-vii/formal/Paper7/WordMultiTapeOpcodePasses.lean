import Paper7.WordMultiTapeOpcodePrinter

/-! Exact head movement and emitted symbols in every passage over a
unary-address field. The input symbols at all visited cells follow from
the ordinary serialized input record, in either scan direction. -/
namespace Paper7.WordSimulation.MultiTape.RecordSource.Printer
open Guarded

def Executes (f : ℤ→Sym) (s : State) (steps : ℕ) (end_ : State) : Prop :=
  run machine (config f s) steps=config f end_

theorem run_add (M : Machine q k B) (s : Config q k B) (n m : ℕ) :
    run M s (n+m)=run M (run M s n) m := by
  induction m with | zero=>rfl | succ m ih=>exact congrArg (step M) ih

theorem Executes.then {f : ℤ→Sym} {s t u : State} {n m : ℕ} (a : Executes f s n t) (b : Executes f t m u) :
    Executes f s (n+m) u := by unfold Executes at *;rw [run_add,a,b]

theorem first (f : ℤ→Sym) (s : State) (x : Sym) (h : f s.pc=x) : Executes f s 1 (go s x) := by
  change step machine (config f s)=_
  rw [one,h]

def repeated (x : Option Cmd) : ℕ→List Cmd | 0=>[] | n+1=>x.toList++repeated x n

theorem some_repeat (op : Cmd) (n : ℕ) : repeated (some op) n=List.replicate n op := by
  induction n with | zero=>rfl | succ n ih=>simp [repeated,ih,List.replicate_succ]

theorem none_repeat (n : ℕ) : repeated none n=[] := by induction n <;> simp_all [repeated]

theorem ticks_pass (f : ℤ→Sym) (ph : Phase) (dir : Fin 3) (out : Option Cmd)
    (cmd : action ph .tick=⟨ph,dir,out⟩) (n : ℕ) (pos : ℤ) (xs : List Cmd)
    (has : ∀i : Fin n,f (pos+(i.val:ℤ)*displacement dir)=.tick) :
    Executes f ⟨ph,pos,xs⟩ n ⟨ph,pos+(n:ℤ)*displacement dir,xs++repeated out n⟩ := by
  induction n generalizing pos xs with
  | zero=>simp [Executes,run,repeated]
  | succ n ih=>
    let d:=displacement dir
    have at_ : f pos=.tick:=by simpa using has ⟨0,by omega⟩
    have head : Executes f ⟨ph,pos,xs⟩ 1 ⟨ph,pos+d,xs++out.toList⟩ := by
      simpa only [go,cmd,d] using first f ⟨ph,pos,xs⟩ _ at_
    have tail : ∀i : Fin n,f (pos+d+(i.val:ℤ)*displacement dir)=.tick := by
      intro i
      convert has i.succ using 2;dsimp [d];ring
    have next:=head.then (ih (pos+d) (xs++out.toList) tail)
    have endpos : pos+d+(n:ℤ)*displacement dir=pos+((n+1:ℕ):ℤ)*displacement dir := by dsimp [d];ring
    simpa only [Nat.one_add,endpos,List.append_assoc,repeated] using next

def Loaded (f : ℤ→Sym) (pos : ℤ) (xs : List Sym) := ∀i : Fin xs.length,f (pos+i.val)=xs.get i

theorem loaded_parts (f : ℤ→Sym) (pos : ℤ) (xs ys : List Sym) (h : Loaded f pos (xs++ys)) :
    Loaded f pos xs ∧ Loaded f (pos+xs.length) ys := by
  constructor
  · intro i
    have idx : i.val<(xs++ys).length:=by simp;omega
    simpa only [List.get_eq_getElem,List.getElem_append_left i.isLt] using h ⟨i.val,idx⟩
  · intro i
    have idx : xs.length+i.val<(xs++ys).length:=by simp
    have result:=h ⟨xs.length+i.val,idx⟩
    simpa [List.getElem_append_right,add_assoc] using result

theorem record_parts (f : ℤ→Sym) (pos : ℤ) (x : Fetch) (h : Loaded f pos (record x)) :
    f pos=.begin ∧ (∀i : Fin x.addr,f (pos+1+i.val)=.tick) ∧ f (pos+1+x.addr)=.call x.instr := by
  refine ⟨by simpa [record] using h ⟨0,by simp [record]⟩,?_,?_⟩
  · intro i
    have idx : i.val+1<(record x).length:=by rw [record_len];omega
    have X:=h ⟨i.val+1,idx⟩
    have middle : (record x)[i.val+1]=.tick:=by simp [record,List.getElem_append_left (by simp : i.val<(List.replicate x.addr Sym.tick).length)]
    simp only [List.get_eq_getElem,middle] at X
    convert X using 2;push_cast;omega
  · have idx : x.addr+1<(record x).length:=by rw [record_len];omega
    have X:=h ⟨x.addr+1,idx⟩
    have last : (record x)[x.addr+1]=.call x.instr:=by simp [record,List.getElem_append_right]
    simp only [List.get_eq_getElem,last] at X
    convert X using 2;push_cast;omega

end Paper7.WordSimulation.MultiTape.RecordSource.Printer
#print axioms Paper7.WordSimulation.MultiTape.RecordSource.Printer.ticks_pass

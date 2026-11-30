import Paper7.WordMultiTapeOpcodeCompile

/-! A second finite-table pass moves the newly printed program head to
its origin at unit speed. The execution phase reads the five actual low
tracks of that tape; it is never initialized with a replacement stream. -/
namespace Paper7.WordSimulation.MultiTape.RecordSource.Printer
open Guarded
open DNNF.OrdinaryFile.Writer

def rewindCommand (v : Query 2 2 7→Bool) : Action 2 2 7 :=
  ⟨fun i=>v (.inl i),fun i j=>v (.inr (i,j)),![1,0]⟩

def rewind : Machine 2 2 7 := ⟨Vector.ofFn (fun i=>some (rewindCommand (decodeKey i)))⟩

def back (C : Config 2 2 7) (n : ℕ) : Config 2 2 7 :=
  {C with head:=fun i=>if i=1 then C.head i-n else C.head i}

theorem step_back (C : Config 2 2 7) : step rewind C=back C 1 := by
  have table : rewind.table[code (read C)]=some (rewindCommand (read C)) := by
    change (Vector.ofFn _)[(code (read C)).val]=_
    rw [Vector.getElem_ofFn,decode_code]
  change applyAction ((rewind.table[code (read C)]).getD _) C=_
  rw [table]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    fin_cases i <;> simp [rewindCommand,displacement]
    omega
  · funext i z j
    change (if z=C.head i then C.tape i (C.head i) j else C.tape i z j)=_
    by_cases e : z=C.head i <;> simp [e]

theorem backward (C : Config 2 2 7) (n : ℕ) : run rewind C n=back C n := by
  induction n with
  | zero=>
    apply Config.mk.injEq .. |>.mpr
    exact ⟨rfl,funext (fun i=>by simp),rfl⟩
  | succ n ih=>
    change step rewind (run rewind C n)=_
    rw [ih,step_back]
    apply Config.mk.injEq .. |>.mpr
    refine ⟨rfl,funext (fun i=>?_),rfl⟩
    by_cases eq : i=1 <;> simp [back,eq]
    omega

def printed (xs : List Fetch) :=
  MultiTape.run machine (config (sourceTape (file xs)) ⟨.start,0,[]⟩) (xs.map ticks).sum

def recovered (xs : List Fetch) := MultiTape.run rewind (printed xs) (xs.flatMap instructions).length

def handoff (R : Config 2 2 7) (mem : ℤ→Bool) : Config 3 3 5 :=
  let initial:=Guarded.config (fun _=>.plain .halt) (Interpreter.fresh mem)
  { initial with
    head:=fun i=>if i=0 then R.head 1 else initial.head i
    tape:=fun i z j=>if i=0 then R.tape 1 z ⟨j.val,j.isLt.trans (by decide)⟩ else initial.tape i z j }

theorem lower_track (c : Cmd) (j : Fin 5) : symbol (.call c) ⟨j.val,j.isLt.trans (by decide)⟩=glyph c j := rfl

theorem reused (xs : List Fetch) (mem : ℤ→Bool) :
    handoff (recovered xs) mem=Guarded.config (tape (xs.flatMap instructions)) (Interpreter.fresh mem) := by
  let op:=xs.flatMap instructions
  have done:=generate xs
  have here : (printed xs).head 1=op.length:=done.2.1
  have written : ∀i j,(printed xs).tape 1 i j=symbol (.call (tape op i)) j:=done.2.2.1
  rw [recovered,backward]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext j
    fin_cases j <;> simp [back,Guarded.config,Interpreter.fresh,Interpreter.pick,here,op]
  · funext j z i
    fin_cases j
    · change (printed xs).tape 1 z ⟨i.val,i.isLt.trans (by decide)⟩=glyph (tape op z) i
      rw [written,lower_track]
    · rfl
    · rfl

theorem relative_cost (xs : List Fetch) :
    (file xs).length≤2*(xs.flatMap instructions).length ∧
    (xs.map ticks).sum+2*(xs.flatMap instructions).length≤6*(xs.flatMap instructions).length := by
  induction xs with
  | nil=>simp [file]
  | cons x xs ih=>
    simp only [file,List.flatMap_cons,List.length_append,record_len,List.map_cons,List.sum_cons,
      instructions,visit_length,ticks] at *
    omega

end Paper7.WordSimulation.MultiTape.RecordSource.Printer
#print axioms Paper7.WordSimulation.MultiTape.RecordSource.Printer.reused

import Paper7.WordMultiTapeUnmaskedFile

/-! A witness generator may interleave runs of physically addressed
Boolean rows with unmasked output segments. Zero-valued outputs consume
one tape position too. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile
open MultiTape MultiTape.Interpreter MultiTape.RecordSource

structure Chunk where
  work : List Interpreter.Row
  emit : List ℕ
def Chunk.records (c : Chunk):=Flat.OutputFile.records c.work c.emit
def Chunk.memory (c : Chunk) (m : ℤ → Bool):=rows 0 m c.work
def Chunk.bits (c : Chunk) (m : ℤ → Bool):=c.emit.map (fun j : ℕ=>c.memory m j)
def records (cs : List Chunk):=cs.flatMap Chunk.records
def result : List Chunk → (ℤ → Bool) → (ℤ → Bool)×List Bool
  | [],m=>(m,[])
  | c::cs,m=>let tail:=result cs (c.memory m);(tail.1,c.bits m++tail.2)

theorem joined (cs ds : List Chunk) (m : ℤ → Bool):
    result (cs++ds) m=let a:=result cs m;let b:=result ds a.1;(b.1,a.2++b.2):=by
  induction cs generalizing m with
  | nil=>simp [result]
  | cons c cs ih=>simp only [List.cons_append,result,ih,List.append_assoc]

theorem paste_join (p : ℤ) (f : ℤ → Bool) (a b : List Bool):
    paste p f (a++b)=paste (p+a.length) (paste p f a) b:=by
  induction a generalizing p f with
  | nil=>simp [paste]
  | cons x xs ih=>
    simp only [List.cons_append,paste,List.length_cons,ih,Nat.cast_add,Nat.cast_one]
    rw [show p+1+xs.length=p+(xs.length+1) by omega]

theorem chunk_exec (c : Chunk) (s : Interpreter.State) (at0:s.ptr=0) (live:s.stopped=false):
    let e:=Guarded.eval (StreamCode.ops c.records) s
    e.ptr=0 ∧ e.stopped=false ∧ e.mem=c.memory s.mem ∧ 
    e.out=s.out+(c.bits s.mem).length ∧ e.stream=paste s.out s.stream (c.bits s.mem):=by
  rw [Chunk.records,Flat.OutputFile.expansion,Guarded.ordinary,booleanProgram,Interpreter.eval_append]
  have A:=lines_value c.work s live
  let z:=Interpreter.eval (lines c.work) s
  change z.pc=_ ∧ z.ptr=_ ∧ z.out=_ ∧ z.stopped=false ∧ z.mem=_ ∧ z.stream=_ at A
  rw [emits_value c.emit z A.2.2.2.1]
  simp only [A.2.1,at0,A.2.2.2.1,A.2.2.2.2.1,A.2.2.1,A.2.2.2.2.2,
    Chunk.bits,Chunk.memory,List.length_map,zero_add,and_self]

theorem all_exec (cs : List Chunk) (s : Interpreter.State) (at0:s.ptr=0) (live:s.stopped=false):
    let e:=Guarded.eval (StreamCode.ops (records cs)) s
    let a:=result cs s.mem
    e.ptr=0 ∧ e.stopped=false ∧ e.mem=a.1 ∧ e.out=s.out+a.2.length ∧ e.stream=paste s.out s.stream a.2:=by
  induction cs generalizing s with
  | nil=>simpa [records,StreamCode.ops,Guarded.eval,result,paste] using And.intro at0 live
  | cons c cs ih=>
    let z:=Guarded.eval (StreamCode.ops c.records) s
    obtain ⟨p,ok,mem,out,stream⟩:=chunk_exec c s at0 live
    have T:=ih z p ok
    have op:Guarded.eval (StreamCode.ops (records (c::cs))) s=Guarded.eval (StreamCode.ops (records cs)) z:=by
      simp only [records,List.flatMap_cons,StreamCode.ops,List.flatMap_append,Guarded.eval_append,z]
    rw [op];simp only [result]
    have zm:z.mem=c.memory s.mem:=mem
    have zo:z.out=s.out+(c.bits s.mem).length:=out
    have zs:z.stream=paste s.out s.stream (c.bits s.mem):=stream
    refine ⟨T.1,T.2.1,?_,?_,?_⟩
    · rw [←zm];exact T.2.2.1
    · rw [T.2.2.2.1,zo,zm,List.length_append,Nat.cast_add,add_assoc]
    · rw [T.2.2.2.2,zo,zs,zm,paste_join]

theorem live (cs : List Chunk):∀i∈records cs,i.instr≠.plain .halt:=by
  intro i h;obtain ⟨c,_,hc⟩:=List.mem_flatMap.mp h;exact Flat.OutputFile.live _ _ i hc

end Paper7.WordSimulation.PackedLog.Reply.PublicFile
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.all_exec

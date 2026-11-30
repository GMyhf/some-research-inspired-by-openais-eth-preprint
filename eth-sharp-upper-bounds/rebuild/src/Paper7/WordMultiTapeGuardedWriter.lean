import Paper7.WordMultiTapeGuarded

/-! The concrete output driver visits an enable address, visits its data
address, conditionally appends the data bit, and returns to the memory
origin. The instruction stream never depends on the enabled positions. -/
namespace Paper7.WordSimulation.MultiTape.Guarded
open Interpreter

def visit (n : ℕ) (c : Cmd) :=
  (List.replicate n Op.right).map Cmd.plain++(c::(List.replicate n Op.left).map Cmd.plain)

theorem visit_length (n : ℕ) (c : Cmd) : (visit n c).length=2*n+1 := by simp [visit];omega

theorem visit_value (n : ℕ) (c : Cmd) (s : State) (on_ : s.stopped=false) :
    eval (visit n c) s=Interpreter.eval (access n (resolve c s.a)) s := by
  simp only [visit,access,Guarded.eval_append,ordinary,Guarded.eval,Interpreter.eval_append,Interpreter.eval,right_steps _ _ on_]

def loadAndEmit (p : ℕ×ℕ) := (access p.1 .loadA).map Cmd.plain++visit p.2 .emitIf

theorem cell_steps (p : ℕ×ℕ) : (loadAndEmit p).length=2*(p.1+p.2)+2 := by simp [loadAndEmit,access_length,visit_length];omega

theorem cell_live (p : ℕ×ℕ) : ∀c∈loadAndEmit p,c≠.plain .halt := by
  intro c hit
  rcases List.mem_append.mp hit with first|second
  · obtain ⟨op,ho,rfl⟩:=List.mem_map.mp first
    exact fun eq=>access_live p.1 _ (by decide : Op.loadA≠.halt) op ho (Cmd.plain.inj eq)
  · simp [visit,List.mem_replicate] at second
    rintro rfl
    simp at second

def commit (p : ℕ×ℕ) (s : State) : State :=
  let active:=s.mem (s.ptr+p.1)
  let bit:=s.mem (s.ptr+p.2)
  { s with
    pc:=s.pc+(2*(p.1+p.2)+2:ℕ)
    a:=active
    b:=if active then s.b else bit
    out:=if active then s.out+1 else s.out
    stream:=if active then Function.update s.stream s.out bit else s.stream }

theorem cell_value (p : ℕ×ℕ) (s : State) (on_ : s.stopped=false) :
    eval (loadAndEmit p) s=commit p s := by
  rw [loadAndEmit,Guarded.eval_append,ordinary,at_loadA _ _ on_,
    visit_value _ _ {s with pc:=s.pc+(2*p.1+1:ℕ),a:=s.mem (s.ptr+p.1)} on_]
  cases h : s.mem (s.ptr+p.1)
  · simp only [resolve,Bool.false_eq_true,if_false]
    rw [at_loadB {s with pc:=s.pc+(2*p.1+1:ℕ),a:=false} _ on_]
    simp [commit,h];omega
  · simp only [resolve,if_true]
    rw [at_emit {s with pc:=s.pc+(2*p.1+1:ℕ),a:=true} _ on_]
    simp [commit,h];omega

def fields (mem : ℤ→Bool) (h : ℤ) : List (ℕ×ℕ)→List Bool
  | []=>[]
  | p::ps=>if mem (h+p.1) then mem (h+p.2)::fields mem h ps else fields mem h ps

def driver (ps : List (ℕ×ℕ)) := ps.flatMap loadAndEmit

theorem driver_live (ps : List (ℕ×ℕ)) : ∀c∈driver ps,c≠.plain .halt := by
  intro c hit
  obtain ⟨p,_,hp⟩:=List.mem_flatMap.mp hit
  exact cell_live p _ hp

theorem driver_value (ps : List (ℕ×ℕ)) (s : State) (alive : s.stopped=false) :
    let z:=eval (driver ps) s
    let bs:=fields s.mem s.ptr ps
    z.pc=s.pc+(driver ps).length ∧ z.ptr=s.ptr ∧ z.out=s.out+bs.length ∧
      z.mem=s.mem ∧ z.stream=paste s.out s.stream bs := by
  induction ps generalizing s with
  | nil=>simp [driver,Guarded.eval,fields,paste]
  | cons p ps ih=>
    let t:=commit p s
    have step_:=cell_value p s alive
    obtain ⟨pc,ptr,out,mem,stream⟩:=ih t alive
    have ex : eval (driver (p::ps)) s=eval (driver ps) t := by
      change eval (loadAndEmit p++driver ps) s=_
      rw [Guarded.eval_append,step_]
    dsimp only
    rw [ex]
    refine ⟨?_,ptr,?_,mem,?_⟩
    · rw [pc]
      change s.pc+(2*(p.1+p.2)+2:ℕ)+(driver ps).length=s.pc+((driver (p::ps)).length:ℕ)
      change _=s.pc+((loadAndEmit p++driver ps).length:ℕ)
      rw [List.length_append,cell_steps,Nat.cast_add];omega
    · rw [out]
      cases h : s.mem (s.ptr+p.1) <;> simp [t,commit,fields,h]
      omega
    · rw [stream]
      cases h : s.mem (s.ptr+p.1) <;> simp [t,commit,fields,h,paste]

theorem driver_cost (ps : List (ℕ×ℕ)) (A : ℕ) (small : ∀p∈ps,p.1≤A ∧ p.2≤A) :
    (driver ps).length≤ps.length*(4*A+2) := by
  induction ps with
  | nil=>simp [driver]
  | cons p ps ih=>
    obtain ⟨a,b⟩:=small _ List.mem_cons_self
    have tail:=ih (fun j h=>small j (List.mem_cons_of_mem _ h))
    change (loadAndEmit p++driver ps).length≤(ps.length+1)*(4*A+2)
    rw [List.length_append,cell_steps,Nat.succ_mul ps.length];omega

def program (rs : List Row) (ps : List (ℕ×ℕ)) := (lines rs).map Cmd.plain++driver ps

theorem actual (rs : List Row) (ps : List (ℕ×ℕ)) (mem : ℤ→Bool) :
    let code:=program rs ps
    let bs:=fields (rows 0 mem rs) 0 ps
    let C:=run machine (config (tape code) (fresh mem)) code.length
    C.head 0=code.length ∧ C.head 1=0 ∧ C.head 2=bs.length ∧ ∀j : Fin bs.length,C.tape 2 j.val 0=bs.get j := by
  let code:=program rs ps
  let s:=fresh mem
  let t:=Interpreter.eval (lines rs) s
  have live : ∀c∈code,c≠.plain .halt := by
    intro c h
    rcases List.mem_append.mp h with normal|out
    · obtain ⟨op,ho,rfl⟩:=List.mem_map.mp normal
      exact fun eq=>lines_live rs op ho (Cmd.plain.inj eq)
    · exact driver_live ps _ out
  have whole:=segment (tape code) s code rfl live (from_tape code)
  have ev : eval code s=eval (driver ps) t := by rw [show code=(lines rs).map Cmd.plain++driver ps from rfl,Guarded.eval_append,ordinary]
  obtain ⟨pc,dp,op,alive,m,_⟩:=lines_value rs s rfl
  obtain ⟨P,D,O,_,S⟩:=driver_value ps t alive
  change t.pc=0+(lines rs).length at pc
  change t.ptr=0 at dp
  change t.out=0 at op
  change t.mem=rows 0 mem rs at m
  dsimp only
  change _∧_∧_∧_
  rw [whole,ev]
  change (eval (driver ps) t).pc=_ ∧ (eval (driver ps) t).ptr=0 ∧ (eval (driver ps) t).out=_ ∧ _
  refine ⟨?_,D.trans dp,?_,?_⟩
  · rw [P,pc,zero_add]
    simp only [program,List.length_append,List.length_map,Nat.cast_add]
  · rw [O,op,dp,m,zero_add]
  · intro i
    change (eval (driver ps) t).stream i.val=_
    rw [S,op,dp,m]
    simpa using paste_at 0 t.stream (fields (rows 0 mem rs) 0 ps) i

theorem price (rs : List Row) (ps : List (ℕ×ℕ)) (A : ℕ)
    (fit : ∀r∈rs,r.first≤A ∧ r.second≤A ∧ r.dst≤A) (out : ∀p∈ps,p.1≤A ∧ p.2≤A) :
    (program rs ps).length≤rs.length*(6*A+3)+ps.length*(4*A+2) := by
  have g:=gate_work rs [] A fit (by simp)
  simp only [booleanProgram,emits,List.flatMap_nil,List.append_nil,List.length_nil,Nat.zero_mul,Nat.add_zero] at g
  simpa [program] using Nat.add_le_add g (driver_cost ps A out)

end Paper7.WordSimulation.MultiTape.Guarded
#print axioms Paper7.WordSimulation.MultiTape.Guarded.actual
#print axioms Paper7.WordSimulation.MultiTape.Guarded.price

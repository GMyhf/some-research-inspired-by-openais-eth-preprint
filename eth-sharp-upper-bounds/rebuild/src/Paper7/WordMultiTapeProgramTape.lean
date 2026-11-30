import Paper7.WordMultiTapeInterpreter

/-! Physical execution of a complete instruction segment, including every
unit program-head and data-head movement. The two-way excursions implement
a named cell access and return the data head to its starting position. -/
namespace Paper7.WordSimulation.MultiTape.Interpreter

def eval : List Op→State→State
  | [],s=>s
  | op::rest,s=>eval rest (go op s)

theorem eval_append (xs ys : List Op) (s : State) : eval (xs++ys) s=eval ys (eval xs s) := by
  induction xs generalizing s with | nil=>rfl | cons op xs ih=>exact ih _

theorem run_first {q k B : ℕ} (M : Machine q k B) (C : Config q k B) (n : ℕ) :
    run M C (n+1)=run M (step M C) n := by
  induction n with | zero=>rfl | succ n ih=>exact congrArg (step M) ih

def Loaded (prog : ℤ→Op) (pc : ℤ) (xs : List Op) := ∀i : Fin xs.length,prog (pc+i.val)=xs.get i

theorem segment (prog : ℤ→Op) (s : State) (xs : List Op) (on_ : s.stopped=false)
    (live : ∀x∈xs,x≠.halt) (loaded : Loaded prog s.pc xs) :
    run machine (embed prog s) xs.length=embed prog (eval xs s) := by
  induction xs generalizing s with
  | nil=>rfl
  | cons a rest ih=>
    have instr : prog s.pc=a := by simpa using loaded ⟨0,by simp⟩
    have before : a≠.halt := live _ List.mem_cons_self
    have next : (go a s).stopped=false := by simp [go,on_,before]
    have pc : (go a s).pc=s.pc+1 := by simp [go,on_]
    have left_ : ∀z∈rest,z≠.halt := fun z hz=>live z (List.mem_cons_of_mem _ hz)
    have body : Loaded prog (go a s).pc rest := by
      intro i
      have read:=loaded (i.succ)
      have plus : (go a s).pc+i.val=s.pc+(i.succ.val:ℤ) := by rw [pc]; change s.pc+1+(i.val:ℤ)=s.pc+((i.val+1:ℕ):ℤ);push_cast;omega
      rw [plus]
      exact read
    rw [List.length_cons,run_first,one,instr]
    exact ih _ next left_ body

def programTape (xs : List Op) (pc : ℤ) : Op :=
  if pc<0 then .halt else xs[pc.toNat]?.getD .halt

theorem loaded_start (xs : List Op) : Loaded (programTape xs) 0 xs := by
  intro i
  simp [programTape]

theorem go_left (s : State) (live : s.stopped=false) :
    go .left s={s with pc:=s.pc+1,ptr:=s.ptr-1} := by
  cases s
  simp_all [go,direction,displacement,datum,sub_eq_add_neg]

theorem go_right (s : State) (live : s.stopped=false) :
    go .right s={s with pc:=s.pc+1,ptr:=s.ptr+1} := by
  cases s
  simp_all [go,direction,displacement,datum]

theorem go_loadA (s : State) (live : s.stopped=false) :
    go .loadA s={s with pc:=s.pc+1,a:=s.mem s.ptr} := by
  cases s
  simp_all [go,direction,displacement,datum]

theorem go_loadB (s : State) (live : s.stopped=false) :
    go .loadB s={s with pc:=s.pc+1,b:=s.mem s.ptr} := by
  cases s
  simp_all [go,direction,displacement,datum]

theorem go_write (s : State) (T : Fin 16) (live : s.stopped=false) :
    go (.write T) s={s with pc:=s.pc+1,mem:=Function.update s.mem s.ptr (truth T s.a s.b)} := by
  cases s
  simp_all [go,direction,displacement,datum]

theorem go_emit (s : State) (live : s.stopped=false) :
    go .emit s={s with pc:=s.pc+1,out:=s.out+1,stream:=Function.update s.stream s.out (s.mem s.ptr)} := by
  cases s
  simp_all [go,direction,displacement,datum]

theorem right_steps (n : ℕ) (s : State) (live : s.stopped=false) :
    eval (List.replicate n .right) s={s with pc:=s.pc+n,ptr:=s.ptr+n} := by
  induction n generalizing s with
  | zero=>simp [eval]
  | succ n ih=>
    rw [List.replicate_succ,eval,go_right s live,ih {s with pc:=s.pc+1,ptr:=s.ptr+1} live]
    simp only [Nat.cast_add,Nat.cast_one]
    congr 1 <;> omega

theorem left_steps (n : ℕ) (s : State) (live : s.stopped=false) :
    eval (List.replicate n .left) s={s with pc:=s.pc+n,ptr:=s.ptr-n} := by
  induction n generalizing s with
  | zero=>simp [eval]
  | succ n ih=>
    rw [List.replicate_succ,eval,go_left s live,ih {s with pc:=s.pc+1,ptr:=s.ptr-1} live]
    simp only [Nat.cast_add,Nat.cast_one]
    congr 1 <;> omega

def access (n : ℕ) (op : Op) := List.replicate n .right ++ op::List.replicate n .left

theorem access_length (n : ℕ) (op : Op) : (access n op).length=2*n+1 := by simp [access];omega

theorem access_live (n : ℕ) (op : Op) (h : op≠.halt) : ∀p∈access n op,p≠.halt := by
  intro p hp
  rcases List.mem_append.mp hp with a|b
  · obtain ⟨_,rfl⟩:=List.mem_replicate.mp a
    decide
  · rcases List.mem_cons.mp b with rfl|tail
    · exact h
    · obtain ⟨_,rfl⟩:=List.mem_replicate.mp tail
      decide

theorem at_loadA (s : State) (n : ℕ) (live : s.stopped=false) :
    eval (access n .loadA) s={s with pc:=s.pc+(2*n+1:ℕ),a:=s.mem (s.ptr+n)} := by
  simp only [access,eval_append,right_steps,eval,go_loadA,left_steps,add_sub_cancel_right,live]
  congr 1; push_cast; omega

theorem at_loadB (s : State) (n : ℕ) (live : s.stopped=false) :
    eval (access n .loadB) s={s with pc:=s.pc+(2*n+1:ℕ),b:=s.mem (s.ptr+n)} := by
  simp only [access,eval_append,right_steps,eval,go_loadB,left_steps,add_sub_cancel_right,live]
  congr 1; push_cast; omega

theorem at_write (s : State) (n : ℕ) (T : Fin 16) (live : s.stopped=false) :
    eval (access n (.write T)) s={s with pc:=s.pc+(2*n+1:ℕ),mem:=Function.update s.mem (s.ptr+n) (truth T s.a s.b)} := by
  simp only [access,eval_append,right_steps,eval,go_write,left_steps,add_sub_cancel_right,live]
  congr 1; push_cast; omega

theorem at_emit (s : State) (n : ℕ) (live : s.stopped=false) :
    eval (access n .emit) s={s with pc:=s.pc+(2*n+1:ℕ),out:=s.out+1,stream:=Function.update s.stream s.out (s.mem (s.ptr+n))} := by
  simp only [access,eval_append,right_steps,eval,go_emit,left_steps,add_sub_cancel_right,live]
  congr 1; push_cast; omega

end Paper7.WordSimulation.MultiTape.Interpreter
#print axioms Paper7.WordSimulation.MultiTape.Interpreter.segment
#print axioms Paper7.WordSimulation.MultiTape.Interpreter.at_write

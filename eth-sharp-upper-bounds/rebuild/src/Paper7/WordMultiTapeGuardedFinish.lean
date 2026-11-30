import Paper7.WordMultiTapeGuardedWriter

/-! Termination at the first blank following the live instruction file.
The single terminal transition leaves both data tapes unchanged. -/
namespace Paper7.WordSimulation.MultiTape.Guarded
open Interpreter

theorem eval_pc (xs : List Cmd) (s : State) (alive : s.stopped=false) (live : (.plain .halt : Cmd)∉xs) :
    (eval xs s).pc=s.pc+xs.length ∧ (eval xs s).stopped=false := by
  induction xs generalizing s with
  | nil=>simpa [eval] using alive
  | cons x xs ih=>
    have here : x≠.plain .halt:=fun e=>live (e ▸ List.mem_cons_self)
    have nh:=live_resolve x here s.a
    have on_ : (go (resolve x s.a) s).stopped=false:=by simp [go,alive,nh]
    obtain ⟨pc,stop⟩:=ih _ on_ (fun h=>live (List.mem_cons_of_mem _ h))
    refine ⟨?_,stop⟩
    change (eval xs (go (resolve x s.a) s)).pc=_
    rw [pc]
    simp [go,alive];omega

def done (s : State) : State:={s with pc:=s.pc+1,stopped:=true}

theorem terminal (s : State) (alive : s.stopped=false) : go .halt s=done s := by
  simp [go,done,alive,direction,displacement,datum]

theorem finite (xs : List Cmd) (m : ℤ→Bool) (live : (.plain .halt : Cmd)∉xs) :
    let f:=tape xs
    let r:=config f (done (eval xs (fresh m)))
    run machine (config f (fresh m)) (xs.length+1)=r ∧ machine.table[code (read r)]=none := by
  let s:=eval xs (fresh m)
  have run_:=segment (tape xs) (fresh m) xs rfl (fun i h e=>live (e ▸ h)) (from_tape xs)
  obtain ⟨pc,active⟩:=eval_pc xs (fresh m) rfl live
  have pos : s.pc=(xs.length:ℤ):=by simpa [fresh,s] using pc
  have eof : tape xs s.pc=.plain .halt:=by rw [pos];simp [tape]
  dsimp only
  constructor
  · change step machine (run machine _ xs.length)=_
    rw [run_]
    change step machine (config (tape xs) s)=_
    rw [one,eof]
    exact congrArg (config (tape xs)) (terminal s active)
  · let C:=config (tape xs) (done s)
    change (Vector.ofFn _)[(code (read C)).val]=_
    rw [Vector.getElem_ofFn,decode_code]
    rfl

end Paper7.WordSimulation.MultiTape.Guarded
#print axioms Paper7.WordSimulation.MultiTape.Guarded.finite

import Paper7.CircuitLanguageDecoderTape
import Paper7.WordMultiTapeSubroutine

/-! An arbitrary actual ordinary decider's final designated register
is stored as one canonical bit on a fresh physical tape. The callee
retains its input layout, even when its original tape count is zero. -/
namespace Paper7.CircuitLanguages.Preparation.DecisionOutput
open Relativized Counter WordSimulation.MultiTape ReductionLanguages Sequential

def state (back written answer : Bool) (i : Fin 3) := if i=0 then back else if i=1 then written else answer
def put (dst : Fin k) (v : Query 3 k 2→Bool) : Action 3 k 2 :=
  ⟨state true true (v (.inl 2)),fun i j=>if i=dst then if j=0 then v (.inl 2) else true else v (.inr (i,j)),fun _=>1⟩
def code (dst : Fin k) (v : Query 3 k 2→Bool) : Option (Action 3 k 2) :=
  if v (.inl 0) && !v (.inl 1) then some (put dst v) else none
def caller (dst : Fin k) : WordSimulation.MultiTape.Machine 3 k 2:=
  ⟨Vector.ofFn (fun i=>code dst (decodeKey i))⟩
theorem fetched (i : Fin k) (C : Config 3 k 2) : (caller i).table[WordSimulation.MultiTape.code (read C)]=code i (read C) := by
  change (Vector.ofFn _)[(WordSimulation.MultiTape.code (read C)).val]=_
  rw [Vector.getElem_ofFn]
  exact congrArg (code i) (decode_code (read C))

def wide (D : Decider) := extended (extended D 1) 1
def destination (D : Decider) : Fin (wide D).k:=Fin.natAdd (extended D 1).k (0:Fin 1)
def interface (D : Decider) : Subroutine.Interface 3 (wide D).q:=
  ⟨fun a=> !(a 0),fun _=>(wide D).control,fun _ b=>state true false (b (wide D).accept)⟩
def device (D : Decider) : Decider:=
  ⟨_,_,Subroutine.machine (interface D) (caller (destination D)) (wide D).machine,
    registers false (state false false false) (fun _=>false),leftRef 2⟩
def entry (D : Decider) (x : Input) : Config 3 (wide D).k 2 := ⟨state false false false,((wide D).initial x).head,((wide D).initial x).tape⟩
theorem singleton (a : Bool) (z : ℤ) (b : Fin 2) :
    RawWriter.sourceCell (Fields.word [a]) z b=if z=0 then if b=0 then a else true else false := by
  by_cases neg : z<0
  · simp [RawWriter.sourceCell,neg,show z≠0 by omega]
  by_cases zero : z=0
  · subst z;fin_cases b <;> rfl
  · have pos : 1≤z.toNat:=by omega
    simp [RawWriter.sourceCell,neg,zero,Fields.word];omega

theorem printed (D : Decider) (x : Input) (t : ℕ) (stop : D.stopped (run D.machine (D.initial x) t)) :
    let b:=(run D.machine (D.initial x) t).register D.accept
    Decoder.At (device D) (destination D) x (Fields.word [b]) (t+3) := by
  let E:=wide D
  let i:=destination D
  let L:=caller i
  let I:=interface D
  let S:=entry D x
  let T:=run E.machine (E.initial x) t
  let a:=T.register E.accept
  let C:=Subroutine.leave I S.register T
  have widened:=TaggedCallee.enlarged D x t stop
  obtain ⟨halt,answer⟩:=TaggedCallee.enlarged (extended D 1) x t widened.1
  have eq : a=(run D.machine (D.initial x) t).register D.accept:=answer.trans widened.2
  have blank:=extra_blank (extended D 1) 1 x t (0:Fin 1) (Nat.succ_pos _)
  have iz : T.head i=0:=blank.1
  have empty (z : ℤ) (b : Fin 2) : T.tape i z b=false:=blank.2 z b
  have init : Subroutine.enter I S=E.initial x:=rfl
  have v:=Subroutine.invocation I L E.machine (fun _=>false) S t ((fetched i S).trans rfl) rfl (init ▸ halt)
  rw [init] at v
  obtain ⟨u,lu,done⟩:=v
  have op : L.table[WordSimulation.MultiTape.code (read C)]=some (put i (read C)):=(fetched i C).trans rfl
  let N:=applyAction (put i (read C)) C
  have jumped : step L C=N:=by unfold step WordSimulation.MultiTape.result;rw [op];rfl
  have path : run (device D).machine ((device D).initial x) (u+1)=leftState T.register N := by
    change step (Subroutine.machine I L E.machine) (run (Subroutine.machine I L E.machine) (leftState (fun _=>false) S) u)=_
    rw [done]
    exact (Subroutine.step_left I L E.machine T.register C (by rw [op];simp)).trans (congrArg (leftState T.register) jumped)
  refine ⟨u+1,by omega,?_,?_,?_⟩
  all_goals rw [path]
  · exact Subroutine.caller_stopped I L E.machine T.register N ((fetched i N).trans rfl) rfl
  · change T.head i+displacement 1=0
    simp [iz,displacement]
  · intro z b
    rw [←eq,singleton]
    change (if z=T.head i then (if i=i then if b=0 then a else true else _) else T.tape i z b)=_
    rw [iz,if_pos rfl,empty]

end Paper7.CircuitLanguages.Preparation.DecisionOutput
#print axioms Paper7.CircuitLanguages.Preparation.DecisionOutput.printed

import Paper7.CircuitLanguageUnaryBoundaries
import Paper7.CircuitLanguagePhysicalPreimage

/-! Every raw input, including a malformed pair, is extended to a real
self-delimiting pair in linear physical time. On an original pair this
only appends zero cells after the candidate witness. -/
namespace Paper7.CircuitLanguages.Preparation.Normalizer
open Relativized Counter UnaryFields WordSimulation.MultiTape
open WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def norm (w : Word) := w++List.replicate (w.length+1) false

theorem pair (q y : Word) : norm (Tagged.pairWord q y)=Tagged.pairWord q
    (y++List.replicate ((Tagged.pairWord q y).length+1) false) := by
  simp [norm,Tagged.pairWord,List.append_assoc]

theorem typed (w : Word) : ∃q y : Word,norm w=Tagged.pairWord q y := by
  let s := split w
  have shape : row s=w := original w
  have budget : used s+(rest s).length=w.length := partition w
  cases h : s.tail with
  | none =>
    have eq : w=List.replicate s.n true := by simpa [row,h] using shape.symm
    have len : w.length=s.n := by simp [eq]
    refine ⟨List.replicate s.n false,[],?_⟩
    simp [norm,Tagged.pairWord,Fields.unary,eq,List.replicate_succ,List.append_assoc]
  | some u =>
    have eq : w=Fields.unary s.n++u := by simpa [Fields.unary,row,h,List.append_assoc] using shape.symm
    let z := u++List.replicate (w.length+1) false
    have bound : s.n≤z.length := by simp [used,rest,h] at budget;simp [z];omega
    refine ⟨z.take s.n,z.drop s.n,?_⟩
    change w++_=Fields.unary (z.take s.n).length++(z.take s.n++z.drop s.n)
    rw [List.take_append_drop,List.length_take,Nat.min_eq_left bound]
    conv_lhs => lhs;rw [eq]
    exact List.append_assoc ..

def program : Piece 1 := ((Piece.ofCode (scan some (fun _=>true))).thenDo
  (.arith (emitUnary 0 false))).thenDo (.write [false])

theorem printed (x : ReductionLanguages.Input) (A : Word→Bool) :
    ∃t : Data 1,Runs program x A Data.empty t (4*x.1+5) ∧ t.word=norm (Fields.bits x) := by
  let r : Fin 1→ℕ := fun _=>x.1
  let s : Store Bool 1 := ⟨r,Fields.bits x⟩
  let a : Data 1 := ⟨x.1,r,Fields.bits x⟩
  have scanRun : Runs (.ofCode (scan some (fun _ : Fin 1=>true))) x A Data.empty a x.1 := by
    refine ⟨(0:Fin 1),?_⟩
    simpa [a,r,Data.empty,sourceWord,Fields.bits] using scan_end x A some (fun _ : Fin 1=>true) Data.empty rfl
  have emit := emitted s (0:Fin 1) false
  have next := run_arith x A (x.1:ℤ) emit
  let b : Data 1 := ⟨x.1,(s.set 0 0).reg,s.out++List.replicate x.1 false⟩
  have tail := run_write [false] x A b
  have full := run_join (run_join scanRun next) tail
  refine ⟨_,run_more full ?_,?_⟩
  · change x.1+1+(3*x.1+1)+1+2≤4*x.1+5;omega
  · change (Fields.bits x++List.replicate x.1 false)++[false]=_
    have len : (Fields.bits x).length=x.1 := by simp [Fields.bits]
    rw [norm,len,List.append_assoc]
    exact congrArg (fun l=>Fields.bits x++l) (List.replicate_append_replicate (n:=x.1) (m:=1) (a:=false))

end Paper7.CircuitLanguages.Preparation.Normalizer
#print axioms Paper7.CircuitLanguages.Preparation.Normalizer.typed
#print axioms Paper7.CircuitLanguages.Preparation.Normalizer.printed

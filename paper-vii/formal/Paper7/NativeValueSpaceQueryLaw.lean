import Paper7.NativeValueSpaceWindowLaw
import Paper7.NativeValueSpaceQueryScan

/-! The actual scanned word fed to the underlying oracle and the
ordinary finite representation of every bounded execution prefix. -/
namespace Paper7.NativeValueOracle.SpaceWindow
open NativeDfsControl NativeDfsControl.Files WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Relativized ReductionLanguages
set_option maxHeartbeats 750000

theorem scan_prefix (mark data:ℕ→Bool) (n:ℕ):scan mark data 0 n=
    (List.range n).flatMap (fun i=>if ∀j:Fin (i+1),mark j.val=true then [data i] else []):=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [scan_succ,ih,List.range_succ,List.flatMap_append,List.flatMap_singleton];simp only [Nat.zero_add]

theorem actual_word (C:Config q k 2) (p:Fin k) (R t:ℕ) (room:t≤R):
    (Timed.word ⟨pack R C,t,room⟩ p)=scan (fun j=>C.tape p (j:ℤ) 1) (fun j=>C.tape p (j:ℤ) 0) 0 t:=by
  let tim:Timed q k:=⟨pack R C,t,room⟩
  have get (j:Fin t) (b:Fin 2):tim.cell p b j=C.tape p (j.val:ℤ) b:=by
    change C.tape p (((R+j.val:ℕ):ℤ)-(R:ℤ)) b=_
    rw [Nat.cast_add];congr 2;omega
  unfold Timed.word;rw [scan_prefix,←List.map_coe_finRange,List.flatMap_map]
  apply List.flatMap_congr;intro i _
  change (if tim.clean p i then [tim.cell p 0 i] else [])=_
  have gate:tim.clean p i ↔ ∀j:Fin (i.val+1),C.tape p (j.val:ℤ) 1=true:=by
    unfold Timed.clean;simp only [get]
  simp only [gate,get]

theorem scanned (M:Relativized.Machine q k) (C:Config q k 2) (i t:ℕ):
    scan (fun j=>C.tape M.port (j:ℤ) 1) (fun j=>C.tape M.port (j:ℤ) 0) i t=M.scan C i t:=by
  induction t generalizing i with
  | zero=>rfl
  | succ t ih=>rw [scan,Relativized.Machine.scan,ih]

def actual (M:Relativized.Machine q k) (A:Files.Word→Bool) (x:Input) (j:ℕ):Config q k 2:=M.execute A 0 (M.initial x) j

theorem succ (M:Relativized.Machine q k) (A:Files.Word→Bool) (x:Input) (j:ℕ):
    actual M A x (j+1)=M.tick A j (actual M A x j):=by
  unfold actual;rw [Relativized.Machine.execute_add]
  simp only [Nat.zero_add,Relativized.Machine.execute]

theorem head_limit (M:Relativized.Machine q k) (A:Files.Word→Bool) (x:Input) (j:ℕ):Inside (actual M A x j) j:=by
  induction j with
  | zero=>intro i;exact ⟨le_rfl,le_rfl⟩
  | succ j ih=>
    intro i;have g:=ih i;rw [succ,physical]
    change -((j+1:ℕ):ℤ)≤(actual M A x j).head i+displacement _ ∧ (actual M A x j).head i+displacement _≤((j+1:ℕ):ℤ)
    unfold displacement;split <;> (try split) <;>push_cast <;>omega

theorem inside_clock (M:Relativized.Machine q k) (A:Files.Word→Bool) (x:Input) (j R:ℕ) (le:j≤R):
    Inside (actual M A x j) R:=by
  intro i;have range_:=head_limit M A x j i;omega

theorem step_ok (M:Relativized.Machine q k) (A:Files.Word→Bool) (x:Input) (R i:ℕ) (room:i+1≤R):
    let w:=pack R (actual M A x i)
    let t:Timed q k:=⟨w,i,show i≤R by omega⟩
    advance M (A (t.word M.port),w)=pack R (actual M A x (i+1)):=by
  let C:=actual M A x i;let b:=A (M.scan C 0 i)
  have spell:Timed.word ⟨pack R C,i,show i≤R by omega⟩ M.port=M.scan C 0 i:=(actual_word C M.port R i (by omega)).trans (scanned M C 0 i)
  have actual_:actual M A x (i+1)=applyAction (chosen M b (read C)) C:=(succ M A x i).trans (physical M A C i)
  change advance M (A (Timed.word ⟨pack R C,i,show i≤R by omega⟩ M.port),pack R C)=_
  rw [spell,actual_]
  exact perform M b C R (inside_clock M A x i R (by omega)) (actual_ ▸ inside_clock M A x (i+1) R room)
end Paper7.NativeValueOracle.SpaceWindow
#print axioms Paper7.NativeValueOracle.SpaceWindow.actual_word
#print axioms Paper7.NativeValueOracle.SpaceWindow.step_ok

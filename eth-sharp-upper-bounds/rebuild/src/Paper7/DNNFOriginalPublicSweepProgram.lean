import Paper7.DNNFOriginalPublicBagSweep
import Paper7.DNNFOriginalPublicSweepControl

/-! A complete width-controlled sweep. The body code is fixed and the
loop guard reads a physical head. Input and output are the exact row
file of the existing insertion block's bank transformation. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode
open Stmt Call

theorem append_sweeps (carry t a x y slot : ℕ) :
    sweep carry t a (x+y) slot=sweep carry t a x slot++sweep carry t a y (location slot a x) := by
  induction x generalizing slot with
  | zero=>simp [sweep,location]
  | succ x ih=>
    rw [Nat.succ_add,sweep,sweep,ih]
    simp [next_slot,List.append_assoc]

namespace SweepControl

def generate : Stmt RecordSource.Sym 23:=.loop (parent 15 (4:Fin 7)) core
def cost (t a w : ℕ):=(1+job t a)*w+1

theorem run (slot carry t a w : ℕ) (out : List RecordSource.Sym) (sep : location slot a w≤carry) (room : carry+a+1≤t) :
    ∃n,n≤cost t a w ∧ Does generate (record slot carry t a w out) n
      (record (location slot a w) carry t a 0 (out++Compare.file (sweep carry t a w slot))) := by
  let emitted:=fun i=>out++Compare.file (sweep carry t a i slot)
  let path:=fun j=>record (location slot a (w-j)) carry t a j (emitted (w-j))
  have reg (j : ℕ) : (path j).reg (parent 15 (4:Fin 7))=j:=at_parent _ _ _
  have size : w≤t:=by
    have mul:=Nat.mul_le_mul_left w (show 1≤a+1 from by omega)
    simp only [Nat.mul_one] at mul
    unfold location at sep;omega
  have body (j : ℕ) (live : j<w) : ∃u,u≤job t a ∧ Does core (path (j+1)) u (path j):=by
    let i:=w-(j+1)
    let pos:=location slot a i
    have step_ : i+1=w-j:=by dsimp [i];omega
    have hi :=Nat.mul_le_mul_right (a+1) (show i+1≤w from by omega)
    rw [Nat.succ_mul] at hi
    have bound : pos+a+1≤carry:=by dsimp [pos,location];unfold location at sep;omega
    obtain ⟨u,hu,ran⟩:=once pos carry t a j (emitted i) bound room (by omega)
    have next : pos+(a+1)=location slot a (w-j):=by rw [←step_];simp [pos,location,Nat.succ_mul,Nat.add_assoc]
    have concat : emitted i++Compare.file (stepRows pos carry t a)=emitted (w-j):=by
      rw [←step_]
      have h:=append_sweeps carry t a i 1 slot
      have lastRow : sweep carry t a 1 pos=stepRows pos carry t a:=List.append_nil _
      change sweep carry t a (i+1) slot=sweep carry t a i slot++sweep carry t a 1 pos at h
      rw [lastRow] at h
      simp only [emitted,h,Compare.add_file,List.append_assoc]
    rw [next,concat] at ran
    exact ⟨u,hu,ran⟩
  obtain ⟨u,hu,done⟩:=bounded_countdown (parent 15 (4:Fin 7)) core path w (job t a) (fun j _=>reg j) body
  have first : path w=record slot carry t a w out:=by simp [path,location,emitted,sweep,Compare.file,RecordSource.file]
  have last : path 0=record (location slot a w) carry t a 0 (emitted w):=by simp [path]
  rw [first,last] at done
  exact ⟨u,hu,done⟩

end SweepControl
end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.SweepControl.run

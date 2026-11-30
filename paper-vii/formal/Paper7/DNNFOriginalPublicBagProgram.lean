import Paper7.DNNFOriginalPublicBagControl

/-! The outer physical count runs through every original name in reverse
source order, including an empty bag or a zero-width field. The runtime
stream is exactly the complete insertion-sort row file. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.BagControl
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode
open Stmt Call

def program : Stmt RecordSource.Sym 33:=.loop (parent 23 (6:Fin 9)) core
def cost (t a w q : ℕ):=(1+job t a w)*q+1

theorem source_next (x a j : ℕ) : location x a (j+1)=location x a j+(a+1):=by
  simp [location,Nat.succ_mul,Nat.add_assoc]

theorem generated (x slot carry t a w q : ℕ) (out : List RecordSource.Sym)
    (fields : location x a q≤slot) (space : location slot a w≤carry) (room : carry+a+1≤t) :
    ∃u,u≤cost t a w q ∧ Does program (record (location x a q) slot carry t a w q out) u
      (record x slot carry t a w 0 (out++Compare.file (sortRows slot carry t a w q x))) := by
  let cursor:=location x a
  let emitted:=fun j=>out++Compare.file (sortRows slot carry t a w (q-j) (cursor j))
  let path:=fun j=>record (cursor j) slot carry t a w j (emitted j)
  have upper : slot≤carry:=(Nat.le_add_right _ _).trans space
  have width_q:=Nat.mul_le_mul_left q (show 1≤a+1 from by omega)
  simp only [Nat.mul_one] at width_q
  have qfit : q≤t:=by unfold location at fields;omega
  have test (j : ℕ) : (path j).reg (parent 23 (6:Fin 9))=j:=at_parent _ _ _
  have body (j : ℕ) (live : j<q) : ∃u,u≤job t a w ∧ Does core (path (j+1)) u (path j):=by
    have next : cursor (j+1)=cursor j+(a+1):=source_next x a j
    have bound : cursor (j+1)≤slot:=(Nat.add_le_add_left (Nat.mul_le_mul_right (a+1) (show j+1≤q from by omega)) x).trans fields
    obtain ⟨u,hu,ran⟩:=once (cursor j) slot carry t a w j (emitted (j+1)) (by omega) space room (by omega)
    have length_ : q-j=(q-(j+1))+1:=by omega
    have concat : emitted (j+1)++Compare.file (insertion slot carry t a w (cursor j))=emitted j:=by
      dsimp only [emitted]
      rw [length_,sortRows,←next,Compare.add_file,List.append_assoc]
    rw [←next,concat] at ran
    exact ⟨u,hu,ran⟩
  obtain ⟨u,hu,ran⟩:=bounded_countdown (parent 23 (6:Fin 9)) core path q (job t a w) (fun j _=>test j) body
  have first : path q=record (location x a q) slot carry t a w q out:=by
    simp [path,emitted,cursor,sortRows,Compare.file,RecordSource.file]
  have last_ : path 0=record x slot carry t a w 0 (out++Compare.file (sortRows slot carry t a w q x)):=by simp [path,emitted,cursor,location]
  rw [first,last_] at ran
  exact ⟨u,hu,ran⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.BagControl
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.BagControl.generated

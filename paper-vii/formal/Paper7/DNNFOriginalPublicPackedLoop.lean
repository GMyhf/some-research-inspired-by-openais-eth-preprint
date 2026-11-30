import Paper7.DNNFOriginalPublicPackedWriter

namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Packed.Writer
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode
open Stmt

def series (x y u v s n : ℕ):=(List.range n).flatMap (fun i=>pair (x+i*s) (y+i*s) (u+i) (v+i))
def loop (s : ℕ) : Stmt RecordSource.Sym 8:=.loop 4 (inner s)
def cost (s a cap : ℕ):=(1+job cap s)*a+1

theorem generated (x y u v s a cap : ℕ) (out : List RecordSource.Sym)
    (hx : x+a*s≤cap) (hy : y+a*s≤cap) (hu : u+a≤cap) (hv : v+a≤cap) :
    ∃t,t≤cost s a cap ∧ Does (loop s) (active x y u v a out) t
      (active (x+a*s) (y+a*s) (u+a) (v+a) 0 (out++file (series x y u v s a))) := by
  let written:=fun i=>out++file (series x y u v s i)
  let path:=fun j=>active (x+(a-j)*s) (y+(a-j)*s) (u+(a-j)) (v+(a-j)) j (written (a-j))
  have descend (j : ℕ) (hj : j<a) : ∃t,t≤job cap s ∧ Does (inner s) (path (j+1)) t (path j):=by
    let i:=a-(j+1)
    have early : i≤a:=by dsimp [i];omega
    have nxt : i+1=a-j:=by dsimp [i];omega
    have shifted : (a-j)*s=i*s+s:=by rw [←nxt,Nat.succ_mul]
    have bound:=Nat.mul_le_mul_right s early
    let S:=active (x+i*s) (y+i*s) (u+i) (v+i) (j+1) (written i)
    have each (r : Fin 8) : S.reg r≤cap:=by fin_cases r <;> simp [S,active] <;> omega
    obtain ⟨t,ht,step⟩:=next (x+i*s) (y+i*s) (u+i) (v+i) j s cap (written i) each
    have out_ : written i++file (pair (x+i*s) (y+i*s) (u+i) (v+i))=written (a-j):=by
      rw [←nxt];simp [written,series,List.range_succ,append_file,List.append_assoc]
    rw [out_] at step
    refine ⟨t,ht,?_⟩
    change Does (inner s) S t (active (x+(a-j)*s) (y+(a-j)*s) (u+(a-j)) (v+(a-j)) j (written (a-j)))
    rw [shifted,←nxt]
    simpa only [Nat.add_assoc,←nxt] using step
  obtain ⟨t,ht,run_⟩:=bounded_countdown 4 (inner s) path a (job cap s) (fun _ _=>rfl) descend
  have entry : path a=active x y u v a out:=by simp [path,written,series,file,Flat.Scatter.program,Compare.file,RecordSource.file]
  have done_ : path 0=active (x+a*s) (y+a*s) (u+a) (v+a) 0 (written a):=by simp [path]
  rw [entry,done_] at run_
  exact ⟨t,ht,run_⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Packed.Writer
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Packed.Writer.generated

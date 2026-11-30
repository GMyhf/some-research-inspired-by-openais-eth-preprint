import Paper7.DNNFOriginalPublicNodeGrid
import Paper7.WordMultiTapeUniformFamily

/-! A single ordinary machine, starting with the finite postorder bits and
their unary length, computes all original-bag ordinals without a supplied
parse stack or any random-access step. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Memory
open WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Interpreter

theorem at_cell (src b N : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (f : ℕ→Bool)
    (before : src.eval v+N.eval v≤b.eval v) (input : ∀i<N.eval v,old ((src.eval v+i:ℕ):ℤ)=f i)
    (t h j : ℕ) (ht : t≤N.eval v) (hh : h<N.eval v+2) (hj : j<N.eval v+1):
    (rows 0 old ((program src b N).rows v)) (addr (b.eval v) (N.eval v) t h j)=lane (history f t) h j:=by
  have cells:=stored src b N v old f before input
  have end_:=Cuboid.level_end (b.eval v) (N.eval v+2) (N.eval v+1) t h j hh hj
  have room:=Nat.mul_le_mul_right ((N.eval v+2)*(N.eval v+1)) (Nat.succ_le_succ ht)
  have bound : addr (b.eval v) (N.eval v) t h j<(limit b N).eval v:=by
    simp only [limit,Term.plus,Term.eval,Bin.eval,Term.times_value,inc,levels,width]
    exact end_.trans_le (Nat.add_le_add_left room _)
  exact (cells _ bound).trans (read_cell old _ _ f _ _ _ hh hj)

def sourceProgram : Family 1:=program zero (.var 0) (.var 0)
def sizes (n : ℕ) (_ : Fin 1):=n
def outputBit (F : Family k) (v : Fin k→ℕ) (m : ℤ→Bool) (u : ℕ) (z : ℤ):=
  (run F.machine (F.boot v m) u).tape ((RecordSource.Physical.Producer.rear (k+F.recordPrinter.scratch)).slot 3) z 0
def stopped (F : Family k) (v : Fin k→ℕ) (m : ℤ→Bool) (u : ℕ):=
  F.machine.table[code (read (run F.machine (F.boot v m) u))]=none
theorem execute_family (F : Family k) :
    ∃C e : ℕ,∀v N,(∀i,v i≤N)→∀m : ℤ→Bool,∃u,u≤C*(N+1)^e ∧
      (∀z,outputBit F v m u z=rows 0 m (F.rows v) z) ∧ stopped F v m u:=F.physical

theorem physical : ∃C e : ℕ,∀xs : List Bool,∃u,u≤C*(xs.length+1)^e ∧
    (∀t≤xs.length,∀h<xs.length+2,∀j<xs.length+1,
      outputBit sourceProgram (sizes xs.length) (bitsAt xs) u (addr xs.length xs.length t h j)=lane (history (source xs) t) h j) ∧
    stopped sourceProgram (sizes xs.length) (bitsAt xs) u:=by
  obtain ⟨C,e,all_⟩:=execute_family sourceProgram
  refine ⟨C,e,?_⟩;intro xs
  obtain ⟨u,hu,mem,stop⟩:=all_ (sizes xs.length) xs.length (fun _=>le_rfl) (bitsAt xs)
  refine ⟨u,hu,?_,stop⟩;intro t ht h hh j hj
  apply (mem _).trans
  apply at_cell zero (.var 0) (.var 0) (sizes xs.length) (bitsAt xs) (source xs) _ _ t h j ht hh hj
  · change 0+xs.length≤xs.length;omega
  · intro i _
    change bitsAt xs ((0+i:ℕ):ℤ)=source xs i
    simp [bitsAt,source]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Memory
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Memory.physical

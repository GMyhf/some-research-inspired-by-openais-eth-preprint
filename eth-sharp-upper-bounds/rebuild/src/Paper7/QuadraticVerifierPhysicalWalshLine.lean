import Paper7.QuadraticVerifierPhysicalArrays

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Cuboid Interpreter
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand

def line (W dest : Term k) (F : Formula (k+3)):Family k:=writeRect (.constant 1) W dest F

theorem written (W dest : Term k) (F : Formula (k+3)) (v : Fin k→ℕ) (old : ℤ→Bool) (f : ℕ→Bool)
    (make:∀m,agree (dest.eval v) old m→∀j<W.eval v,F.Yields (env v 0 0 j) m (dest.eval v+j) (f j)):
    let out:=rows 0 old ((line W dest F).rows v)
    (∀j<W.eval v,out (dest.eval v+j:ℕ)=f j) ∧ agree (dest.eval v) out old:=by
  have grid:=array (.constant 1) W dest F v old (fun _=>f) (by
    intro m prior r hr j hj;have zero:r=0:=by change r<1 at hr;omega
    subst r;simpa only [Nat.zero_mul,Nat.add_zero] using make m prior j hj)
  exact ⟨fun j hj=>by simpa only [Nat.zero_mul,Nat.add_zero] using grid.1 0 (by change 0<1;decide) j hj,grid.2⟩

theorem saved {old m : ℤ→Bool} {b a c : ℕ} (h:Stored old b a q) (agree_:agree b old m) (wider:b≤c):Stored m c a q:=
  lift_stored h agree_ wider

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.written


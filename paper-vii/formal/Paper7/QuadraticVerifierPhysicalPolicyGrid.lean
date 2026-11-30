import Paper7.QuadraticVerifierPhysicalGateBatches
import Paper7.QuadraticVerifierPhysicalGatePatch

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def inside (v : Fin k→ℕ) (i j : ℕ):Fin (k+2)→ℕ:=CounterCode.Stmt.Emitter.extend (CounterCode.Stmt.Emitter.extend v i) j
def line (k : ℕ):Term (k+2):=(last k).up
def col (k : ℕ):Term (k+2):=last (k+1)
theorem li (v : Fin k→ℕ) (i j : ℕ):(line k).eval (inside v i j)=i:=by simp only [line,inside,Term.lifted,last_value]
theorem co (v : Fin k→ℕ) (i j : ℕ):(col k).eval (inside v i j)=j:=last_value ..
theorem twice (a : Term k) (v : Fin k→ℕ) (i j : ℕ):a.up.up.eval (inside v i j)=a.eval v:=by simp only [inside,Term.lifted]
def grid (R C : Term k) (job : Family (k+2)):Family k:=.each R (.each C.up job)

theorem built (R C : Term k) (job : Family (k+2)) (v : Fin k→ℕ) (m : ℤ→Bool) (b : ℕ) (f : ℕ→ℕ→Bool)
    (run_ : ∀i<R.eval v,∀j<C.eval v,∀old : ℤ→Bool,agree b old m→
      let out:=rows 0 old (job.rows (inside v i j));let d:=b+i*C.eval v+j
      out d=f i j ∧ agree d out old):
    Frames m b (C.eval v) (R.eval v) f (rows 0 m ((grid R C job).rows v)):=by
  apply batch;intro i hi start previous
  let e:=CounterCode.Stmt.Emitter.extend v i;let a:=b+i*C.eval v
  have row_:=batch C.up job e start a 1 (fun j _=>f i j) (by
    intro j hj old prior
    have small:j<C.eval v:=by simpa only [e,Term.lifted] using hj
    have keep:agree b old m:=fun h hh=>(prior h (by unfold a;omega)).trans (previous h hh)
    obtain ⟨bit,same⟩:=run_ i hi j small old keep
    refine ⟨?_,?_⟩
    · intro n h;have z:n=0:=by omega
      simpa only [Nat.mul_one,z,Nat.add_zero] using bit
    · simpa only [Nat.mul_one] using same)
  exact ⟨fun j hj=>by simpa only [Nat.mul_one,Nat.add_zero] using row_.1 j (by rwa [Term.lifted]) 0 Nat.zero_lt_one,row_.2⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy.built


import Paper7.QuadraticVerifierPhysicalWalshProduct
import Paper7.QuadraticVerifierPhysicalWalshChoice

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def simple (M at_ j : Term k):Formula k:=
  let N:=successor M
  serialize M j (.bit at_) (remainingL at_.up (last k))
    (remainingQ N.up.up at_.up.up (last k).up (last (k+1)))
def paired (M at_ b j : Term k):Formula k:=
  let N:=successor M
  serialize M j (productC N at_ b) (productL N.up at_.up b.up (last k))
    (productQ N.up.up at_.up.up b.up.up (last k).up (last (k+1)))

theorem simple_value (M at_ j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound : ℕ) (q : Poly (n+1))
    (src:Stored m bound (at_.eval v) q) (dim:M.eval v=n) (inside:j.eval v<polyCells n):
    (simple M at_ j).Yields v m bound (Tape.atCell (q.erase 0) (j.eval v)):=by
  let N:=successor M;have nd:=old_dim M v dim
  refine serialized M j _ _ _ v m bound (q.erase 0) dim inside (read_constant at_ v m bound q src) ?_ ?_
  · intro i;let V:=CounterCode.Stmt.Emitter.extend v i.val
    exact rem_linear at_.up (last k) V m bound q i (by simpa only [V,Term.lifted] using src) (last_value ..)
  · intro i z;let V:=CounterCode.Stmt.Emitter.extend (CounterCode.Stmt.Emitter.extend v i.val) z.val
    exact rem_quad N.up.up at_.up.up (last k).up (last (k+1)) V m bound q i z (by simpa only [V,Term.lifted] using src)
      (by simpa only [V,Term.lifted] using nd) (by simp only [V,Term.lifted,last_value]) (last_value ..)

theorem paired_value (M at_ b j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound : ℕ) (q : Poly (n+1)) (B : Fin n)
    (src:Stored m bound (at_.eval v) q) (dim:M.eval v=n) (bv:b.eval v=B.val) (inside:j.eval v<polyCells n):
    (paired M at_ b j).Yields v m bound (Tape.atCell (padded q B) (j.eval v)):=by
  let N:=successor M;have nd:=old_dim M v dim
  refine serialized M j _ _ _ v m bound (padded q B) dim inside (product_constant N at_ b v m bound q B src nd bv) ?_ ?_
  · intro i;let V:=CounterCode.Stmt.Emitter.extend v i.val
    exact product_linear N.up at_.up b.up (last k) V m bound q B i (by simpa only [V,Term.lifted] using src)
      (by simpa only [V,Term.lifted] using nd) (by simpa only [V,Term.lifted] using bv) (last_value ..)
  · intro i z;let V:=CounterCode.Stmt.Emitter.extend (CounterCode.Stmt.Emitter.extend v i.val) z.val
    exact product_quadratic N.up.up at_.up.up b.up.up (last k).up (last (k+1)) V m bound q B i z (by simpa only [V,Term.lifted] using src)
      (by simpa only [V,Term.lifted] using nd) (by simpa only [V,Term.lifted] using bv) (by simp only [V,Term.lifted,last_value]) (last_value ..)

def nextBit (M at_ j : Term k):Formula k:=binary Bool.or (binary (fun p x=>!p && x) (existsPair M at_) (simple M at_ j))
  (Formula.any M (binary Bool.and (picked M.up at_.up (last k)) (paired M.up at_.up (last k) j.up)))

theorem next_value (M at_ j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound : ℕ) (q : Poly (n+1))
    (src:Stored m bound (at_.eval v) q) (dim:M.eval v=n) (inside:j.eval v<polyCells n):
    (nextBit M at_ j).Yields v m bound (Tape.atCell (next q) (j.eval v)):=by
  let f:=fun b : Fin n=>decide (QuadraticVerifier.pivot (q.slope 0)=some b) && Tape.atCell (padded q b) (j.eval v)
  have choice:=bounded M _ v m bound n f dim (fun b=>by
    let V:=CounterCode.Stmt.Emitter.extend v b.val
    have src':Stored m bound (at_.up.eval V) q:=by simpa only [V,Term.lifted] using src
    have dim':M.up.eval V=n:=by simpa only [V,Term.lifted] using dim
    have part:=paired_value M.up at_.up (last k) j.up V m bound q b src' dim' (last_value ..) (by simpa only [V,Term.lifted] using inside)
    exact binary_results Bool.and _ _ (picked_value M.up at_.up (last k) V m bound q b src' dim' (last_value ..)) (by simpa only [V,Term.lifted] using part))
  have both:=binary_results Bool.or _ _ (binary_results (fun p x=>!p && x) _ _ (exists_value M at_ v m bound q src dim)
    (simple_value M at_ j v m bound q src dim inside)) choice
  refine ⟨both.1,both.2.trans ?_⟩;cases ch:QuadraticVerifier.pivot (q.slope 0) with
  | none=>simp [f,ch,next]
  | some b=>simp [f,ch,next]

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.next_value


import Paper7.QuadraticVerifierPhysicalWalsh

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand

def successor (i : Term k):Term k:=i.plus (.constant 1)
theorem succ_value (i : Term k) (v : Fin k→ℕ) (I : Fin n) (iv:i.eval v=I.val):
    (successor i).eval v=I.succ.val:=by change i.eval v+1=I.val+1;rw [iv]

def remainingL (at_ i : Term k):=lin at_ (successor i)
def remainingQ (N at_ i j : Term k):=directed N at_ (successor i) (successor j)
def lC (N at_ : Term k):=slope N at_ (.constant 0)
def lL (N at_ i : Term k):=link N at_ (.constant 0) (successor i)
def hC (N at_ b : Term k):=slope N at_ (successor b)
def hL (N at_ b i : Term k):=link N at_ (successor b) (successor i)

theorem rem_linear (at_ i : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound : ℕ) (q : Poly (n+1)) (I : Fin n)
    (src:Stored m bound (at_.eval v) q) (iv:i.eval v=I.val):
    (remainingL at_ i).Yields v m bound (Tape.bit ((q.erase 0).l I)):=by
  simpa only [remainingL,Poly.erase,poly_l,Function.comp_apply,Fin.zero_succAbove] using
    lin_value at_ (successor i) v m bound q I.succ src (succ_value i v I iv)

theorem rem_quad (N at_ i j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound : ℕ) (q : Poly (n+1)) (I J : Fin n)
    (src:Stored m bound (at_.eval v) q) (dim:N.eval v=n+1) (iv:i.eval v=I.val) (jv:j.eval v=J.val):
    (remainingQ N at_ i j).Yields v m bound (Tape.bit ((q.erase 0).q I J)):=by
  simpa only [remainingQ,Poly.erase,poly_q,Fin.zero_succAbove] using
    directed_value N at_ (successor i) (successor j) v m bound q I.succ J.succ src dim (succ_value i v I iv) (succ_value j v J jv)

theorem left_const (N at_ : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound : ℕ) (q : Poly (n+1))
    (src:Stored m bound (at_.eval v) q) (dim:N.eval v=n+1):(lC N at_).Yields v m bound (Tape.bit (q.slope 0).c):=by
  simpa only [lC,affinePart,Poly.slope,affine_l,affine_c] using slope_value N at_ (.constant 0) v m bound q 0 src dim rfl

theorem left_lin (N at_ i : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound : ℕ) (q : Poly (n+1)) (I : Fin n)
    (src:Stored m bound (at_.eval v) q) (dim:N.eval v=n+1) (iv:i.eval v=I.val):
    (lL N at_ i).Yields v m bound (Tape.bit ((q.slope 0).l I)):=by
  simpa only [lL,Poly.slope,affine_l,Fin.zero_succAbove] using
    link_value N at_ (.constant 0) (successor i) v m bound q 0 I.succ src dim rfl (succ_value i v I iv)

theorem right_const (N at_ b : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound : ℕ) (q : Poly (n+1)) (B : Fin n)
    (src:Stored m bound (at_.eval v) q) (dim:N.eval v=n+1) (bv:b.eval v=B.val):
    (hC N at_ b).Yields v m bound (Tape.bit ((q.erase 0).l B+(q.erase 0).q B B)):=by
  simpa only [hC,affinePart,Poly.erase,poly_q,poly_l,affine_l,Function.comp_apply,Fin.zero_succAbove] using
    slope_value N at_ (successor b) v m bound q B.succ src dim (succ_value b v B bv)

theorem right_lin (N at_ b i : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound : ℕ) (q : Poly (n+1)) (B I : Fin n)
    (src:Stored m bound (at_.eval v) q) (dim:N.eval v=n+1) (bv:b.eval v=B.val) (iv:i.eval v=I.val):
    (hL N at_ b i).Yields v m bound (Tape.bit ((q.erase 0).q B I+(q.erase 0).q I B)):=by
  simpa only [hL,Poly.erase,poly_q,Fin.zero_succAbove] using
    link_value N at_ (successor b) (successor i) v m bound q B.succ I.succ src dim (succ_value b v B bv) (succ_value i v I iv)

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.right_lin


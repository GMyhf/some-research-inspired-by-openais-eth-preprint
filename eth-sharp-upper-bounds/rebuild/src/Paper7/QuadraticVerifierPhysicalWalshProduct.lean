import Paper7.QuadraticVerifierPhysicalWalshEntries

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand

def cancel (b i : Term k) (f : Formula k):Formula k:=whenEq i b (.fixed false) f
theorem cancelled (b i : Term k) (f : Formula k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound : ℕ) (B I : Fin n) (x : F)
    (bv:b.eval v=B.val) (iv:i.eval v=I.val) (out:f.Yields v m bound (Tape.bit x)):
    (cancel b i f).Yields v m bound (Tape.bit (if I=B then 0 else x)):=by
  have op:=lift_eq i b (.fixed false) f (fixed_yields false v m bound) out
  by_cases h:I=B
  · simpa only [cancel,iv,bv,h,if_true] using op
  · simpa only [cancel,iv,bv,Fin.val_inj,if_neg h] using op

def productC (N at_ b : Term k):=binary Bool.xor (.bit at_) (binary Bool.and (lC N at_) (hC N at_ b))
def productL (N at_ b i : Term k):=cancel b i (binary Bool.xor
  (binary Bool.xor (remainingL at_ i) (binary Bool.and (lC N at_) (hL N at_ b i)))
  (binary Bool.and (hC N at_ b) (lL N at_ i)))
def productQ (N at_ b i j : Term k):=cancel b i (cancel b j (binary Bool.xor (remainingQ N at_ i j)
  (binary Bool.and (lL N at_ i) (hL N at_ b j))))

theorem product_constant (N at_ b : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound : ℕ) (q : Poly (n+1)) (B : Fin n)
    (src:Stored m bound (at_.eval v) q) (dim:N.eval v=n+1) (bv:b.eval v=B.val):
    (productC N at_ b).Yields v m bound (Tape.bit (padded q B).c):=by
  have val_:=binary_results Bool.xor _ _ (read_constant at_ v m bound q src)
    (binary_results Bool.and _ _ (left_const N at_ v m bound q src dim) (right_const N at_ b v m bound q B src dim bv))
  simpa only [productC,padded,poly_c,show (q.erase 0).c=q.c from rfl,Tape.bit_add,Tape.bit_mul] using val_

theorem product_linear (N at_ b i : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound : ℕ) (q : Poly (n+1)) (B I : Fin n)
    (src:Stored m bound (at_.eval v) q) (dim:N.eval v=n+1) (bv:b.eval v=B.val) (iv:i.eval v=I.val):
    (productL N at_ b i).Yields v m bound (Tape.bit ((padded q B).l I)):=by
  let r:=q.erase 0;let l:=q.slope 0
  let x:=r.l I+l.c*(r.q B I+r.q I B)+(r.l B+r.q B B)*l.l I
  have out:(binary Bool.xor (binary Bool.xor (remainingL at_ i) (binary Bool.and (lC N at_) (hL N at_ b i)))
    (binary Bool.and (hC N at_ b) (lL N at_ i))).Yields v m bound (Tape.bit x):=by
    change (binary _ _ _).Yields _ _ _ (Tape.bit ((r.l I+l.c*(r.q B I+r.q I B))+(r.l B+r.q B B)*l.l I))
    rw [Tape.bit_add,Tape.bit_add (r.l I),Tape.bit_mul l.c,Tape.bit_mul (r.l B+r.q B B)]
    exact binary_results _ _ _ (binary_results _ _ _ (rem_linear at_ i v m bound q I src iv)
      (binary_results _ _ _ (left_const N at_ v m bound q src dim) (right_lin N at_ b i v m bound q B I src dim bv iv)))
      (binary_results _ _ _ (right_const N at_ b v m bound q B src dim bv) (left_lin N at_ i v m bound q I src dim iv))
  simpa only [productL,padded,poly_l,r,l,x] using cancelled b i _ v m bound B I x bv iv out

theorem product_quadratic (N at_ b i j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound : ℕ) (q : Poly (n+1)) (B I J : Fin n)
    (src:Stored m bound (at_.eval v) q) (dim:N.eval v=n+1) (bv:b.eval v=B.val) (iv:i.eval v=I.val) (jv:j.eval v=J.val):
    (productQ N at_ b i j).Yields v m bound (Tape.bit ((padded q B).q I J)):=by
  let r:=q.erase 0;let l:=q.slope 0
  let x:=r.q I J+l.l I*(r.q B J+r.q J B)
  have out:(binary Bool.xor (remainingQ N at_ i j) (binary Bool.and (lL N at_ i) (hL N at_ b j))).Yields v m bound (Tape.bit x):=by
    change (binary _ _ _).Yields _ _ _ (Tape.bit (_+_*_))
    rw [Tape.bit_add,Tape.bit_mul]
    exact binary_results _ _ _ (rem_quad N at_ i j v m bound q I J src dim iv jv)
      (binary_results _ _ _ (left_lin N at_ i v m bound q I src dim iv) (right_lin N at_ b j v m bound q B J src dim bv jv))
  have inner:=cancelled b j _ v m bound B J x bv jv out
  have outer:=cancelled b i _ v m bound B I (if J=B then 0 else x) bv iv inner
  by_cases one:I=B <;>by_cases two:J=B <;>simpa [productQ,padded,one,two,x,r,l] using outer

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.product_quadratic


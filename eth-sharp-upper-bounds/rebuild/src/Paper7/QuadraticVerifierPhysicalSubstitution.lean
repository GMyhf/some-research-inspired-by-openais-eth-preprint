import Paper7.QuadraticVerifierPhysicalLinear

namespace Paper7.QuadraticVerifier.RankReduction.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand

def skipped (p i : Term k):=i.plus ((.constant 1 : Term k).minus (p.minus i))
theorem skip_value (p i : Term k) (v : Fin k→ℕ) (P : Fin (n+1)) (I : Fin n) (a:p.eval v=P.val) (b:i.eval v=I.val):
    (skipped p i).eval v=(P.succAbove I).val:=by
  change i.eval v+(1-(p.eval v-i.eval v))=_
  rw [a,b];by_cases h:I.castSucc<P
  · rw [Fin.succAbove_of_castSucc_lt _ _ h];change I.val < P.val at h;change _=I.val;omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)];change ¬I.val < P.val at h;change _=I.val+1;omega

def link (N at_ i j : Term k):=binary Bool.xor (directed N at_ i j) (directed N at_ j i)
theorem link_value (N at_ i j : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (bound : ℕ) (q : Poly n) (I J : Fin n)
    (record:Stored mem bound (at_.eval v) q) (dim:N.eval v=n) (ri:i.eval v=I.val) (rj:j.eval v=J.val):
    (link N at_ i j).Yields v mem bound (Tape.bit (q.q I J+q.q J I)):=by
  rw [Tape.bit_add]
  exact binary_results _ _ _ (directed_value N at_ i j v mem bound q I J record dim ri rj)
    (directed_value N at_ j i v mem bound q J I record dim rj ri)

def newC (N a q p : Term k):=binary Bool.xor (.bit q) (binary Bool.and (.bit a) (slope N q p))
def newL (N a q p i : Term k):=
  let j:=skipped p i
  binary Bool.xor (binary Bool.xor (lin q j) (binary Bool.and (.bit a) (link N q p j))) (binary Bool.and (slope N q p) (slope N a j))
def newQ (N a q p i j : Term k):=
  let u:=skipped p i;let z:=skipped p j
  binary Bool.xor (directed N q u z) (binary Bool.and (slope N a u) (link N q p z))

theorem constant_value (N a q p : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (bound : ℕ)
    (A Q : Poly (n+1)) (P : Fin (n+1)) (ga:Stored mem bound (a.eval v) A) (gq:Stored mem bound (q.eval v) Q)
    (dim:N.eval v=n+1) (pv:p.eval v=P.val):
    (newC N a q p).Yields v mem bound (Tape.bit (replace (affinePart A) P Q).c):=by
  have out:=binary_results Bool.xor _ _ (read_constant q v mem bound Q gq) (binary_results Bool.and _ _
    (read_constant a v mem bound A ga) (slope_value N q p v mem bound Q P gq dim pv))
  simpa only [newC,replace,Poly.addProduct,Poly.slope,Poly.erase,Affine.erase,
    poly_c,affine_c,affinePart,affine_l,Tape.bit_add,Tape.bit_mul] using out

theorem linear_entry (N a q p i : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (bound : ℕ)
    (A Q : Poly (n+1)) (P : Fin (n+1)) (I : Fin n) (ga:Stored mem bound (a.eval v) A) (gq:Stored mem bound (q.eval v) Q)
    (dim:N.eval v=n+1) (pv:p.eval v=P.val) (iv:i.eval v=I.val):
    (newL N a q p i).Yields v mem bound (Tape.bit ((replace (affinePart A) P Q).l I)):=by
  let j:=skipped p i;let J:=P.succAbove I;have j_:j.eval v=J.val:=skip_value p i v P I pv iv
  have out:=binary_results Bool.xor _ _ (binary_results Bool.xor _ _ (lin_value q j v mem bound Q J gq j_)
    (binary_results Bool.and _ _ (read_constant a v mem bound A ga) (link_value N q p j v mem bound Q P J gq dim pv j_)))
    (binary_results Bool.and _ _ (slope_value N q p v mem bound Q P gq dim pv) (slope_value N a j v mem bound A J ga dim j_))
  simpa only [newL,replace,Poly.addProduct,Poly.slope,Poly.erase,Affine.erase,poly_l,affine_c,affine_l,
    Function.comp_apply,affinePart,Tape.bit_add,Tape.bit_mul,j,J] using out

theorem quadratic_entry (N a q p i j : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (bound : ℕ)
    (A Q : Poly (n+1)) (P : Fin (n+1)) (I J : Fin n) (ga:Stored mem bound (a.eval v) A) (gq:Stored mem bound (q.eval v) Q)
    (dim:N.eval v=n+1) (pv:p.eval v=P.val) (iv:i.eval v=I.val) (jv:j.eval v=J.val):
    (newQ N a q p i j).Yields v mem bound (Tape.bit ((replace (affinePart A) P Q).q I J)):=by
  let u:=skipped p i;let z:=skipped p j;let U:=P.succAbove I;let Z:=P.succAbove J
  have one:u.eval v=U.val:=skip_value p i v P I pv iv
  have two:z.eval v=Z.val:=skip_value p j v P J pv jv
  have out:=binary_results Bool.xor _ _ (directed_value N q u z v mem bound Q U Z gq dim one two)
    (binary_results Bool.and _ _ (slope_value N a u v mem bound A U ga dim one) (link_value N q p z v mem bound Q P Z gq dim pv two))
  simpa only [newQ,replace,Poly.addProduct,Poly.slope,Poly.erase,Affine.erase,poly_q,affine_l,
    Function.comp_apply,affinePart,Tape.bit_add,Tape.bit_mul,u,z,U,Z] using out

end Paper7.QuadraticVerifier.RankReduction.Physical
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.quadratic_entry


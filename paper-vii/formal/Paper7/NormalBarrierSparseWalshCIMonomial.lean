import Paper7.NormalBarrierSparseWalshCICondenserConstruction

/-! The binomial outer modulus yields an explicit binary hash matrix.
On a unit input the outer field element is one monomial, so the
polynomial representative and its evaluation need no search. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Condenser
open QuadraticVerifier Polynomial QuotientRecovery
open scoped BigOperators Polynomial Classical
variable {K : Type*} [Field K] [Algebra F K]

def binomial (n : ℕ) (a : K) := Polynomial.X^n-C a

omit [Algebra F K] in
theorem generator_relation (n : ℕ) (a : K) :
    (AdjoinRoot.root (binomial n a))^n=algebraMap K _ a := by
  let g:=binomial n a
  have h : AdjoinRoot.mk g g=0:=AdjoinRoot.mk_self
  change AdjoinRoot.mk g (Polynomial.X^n-C a)=0 at h
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_eq_zero] at h
  exact h

omit [Algebra F K] in
theorem representative (n : ℕ) (pos : 0<n) (a : K) (e : ℕ) :
    let g:=binomial n a
    let gm:g.Monic:=monic_X_pow_sub_C a pos.ne'
    AdjoinRoot.modByMonicHom gm ((AdjoinRoot.root g)^e)=monomial (e%n) (a^(e/n)) := by
  let g:=binomial n a
  let gm:g.Monic:=monic_X_pow_sub_C a pos.ne'
  let P:=monomial (e%n) (a^(e/n))
  have gd : g.natDegree=n:=natDegree_X_pow_sub_C
  have rd : P.degree<g.degree := by
    apply (degree_le_natDegree).trans_lt
    rw [degree_eq_natDegree gm.ne_zero,gd]
    exact_mod_cast (natDegree_monomial_le _).trans_lt (Nat.mod_lt e pos)
  have cert : AdjoinRoot.mk g P=(AdjoinRoot.root g)^e := by
    rw [show P=C (a^(e/n))*Polynomial.X^(e%n) from (C_mul_X_pow_eq_monomial ..).symm]
    rw [map_mul,AdjoinRoot.mk_C,map_pow,map_pow,AdjoinRoot.mk_X]
    change (algebraMap K _ a)^(e/n)*(AdjoinRoot.root g)^(e%n)=_
    rw [←generator_relation n a,←pow_mul,←pow_add,Nat.div_add_mod]
  change AdjoinRoot.modByMonicHom gm ((AdjoinRoot.root g)^e)=P
  rw [←cert,AdjoinRoot.modByMonicHom_mk,(modByMonic_eq_self_iff gm).mpr rd]

theorem message_unit (g : K[X]) (i : Fin w) :
    message g w (unit i)=(AdjoinRoot.root g)^i.val := by
  have eq : series (fun j=>algebraMap F K (unit i j))=Polynomial.X^i.val := by
    unfold series unit
    rw [Finset.sum_eq_single i]
    · simp [monomial_one_right_eq_X_pow]
    · intro j _ ne;simp [Ne.symm ne]
    · simp
  change AdjoinRoot.mk g (series _)=_
  rw [eq,map_pow,AdjoinRoot.mk_X]

theorem column_evaluation (n : ℕ) (pos : 0<n) (a v : K) (b m : ℕ) (i : Fin w) (j : Fin m) :
    let g:=binomial n a
    let gm:g.Monic:=monic_X_pow_sub_C a pos.ne'
    let e:=i.val*(2^b)^j.val
    output gm (2^b) m (message g w (unit i)) v j=a^(e/n)*v^(e%n) := by
  dsimp only
  rw [output,coord,message_unit,←pow_mul,representative n pos,eval_monomial]

end Paper7.NormalBarrier.SparseWalshCI.Condenser
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.column_evaluation

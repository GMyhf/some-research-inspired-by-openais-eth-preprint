import Paper7.NormalBarrierSparseWalshCICondenserAlgebra

/-! The actual GUV neighbor evaluates remainder representatives of
successive powers. Its interpolation monomials reduce in the quotient
to the distinct powers indexed by the base-u digit words. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Condenser
open Polynomial Finset
open scoped Polynomial BigOperators Classical
variable {K : Type*} [Field K] {g : K[X]} (gm : g.Monic)

def coord (u : ℕ) (z : AdjoinRoot g) (i : ℕ) : K[X] := AdjoinRoot.modByMonicHom gm (z^(u^i))
def output (u m : ℕ) (z : AdjoinRoot g) (a : K) (i : Fin m) := (coord gm u z i.val).eval a

def weight {R : Type*} [CommMonoid R] (u j : ℕ) (v : Fin m→R) := ∏i,(v i)^digit u j i.val
def term (u m j : ℕ) (z : AdjoinRoot g) := weight u j (fun i:Fin m=>coord gm u z i.val)

theorem coord_degree (notOne : g≠1) (u : ℕ) (z : AdjoinRoot g) (i : ℕ) :
    (coord gm u z i).natDegree≤g.natDegree-1 := by
  obtain ⟨p,hp⟩:=AdjoinRoot.mk_surjective (z^(u^i))
  rw [coord,←hp,AdjoinRoot.modByMonicHom_mk]
  have bound:=natDegree_modByMonic_lt p gm notOne
  omega

theorem term_degree (notOne : g≠1) (up : 0<u) (m j : ℕ) (z : AdjoinRoot g) :
    (term gm u m j z).natDegree≤m*((u-1)*(g.natDegree-1)) := by
  calc
    _≤∑i:Fin m,((coord gm u z i.val)^digit u j i.val).natDegree := natDegree_prod_le _ _
    _≤∑_i:Fin m,((u-1)*(g.natDegree-1)) := by
      apply sum_le_sum;intro i _
      have digs : digit u j i.val≤u-1 := by
        unfold digit;have:=Nat.mod_lt (j/u^i.val) up;omega
      exact natDegree_pow_le.trans (Nat.mul_le_mul digs (coord_degree gm notOne u z i.val))
    _=_ := by simp

theorem term_eval (u m j : ℕ) (z : AdjoinRoot g) (a : K) :
    (term gm u m j z).eval a=weight u j (output gm u m z a) := by
  simp only [term,weight,output,eval_prod,eval_pow]

theorem term_residue [Fact (Irreducible g)] (up : 0<u) (fits : j<u^m) (z : AdjoinRoot g) :
    AdjoinRoot.mk g (term gm u m j z)=z^j := by
  simp only [term,weight,map_prod,map_pow,coord,AdjoinRoot.mk_leftInverse gm _]
  exact mono_eval u m j up fits z

def substitution (u m : ℕ) (p : Fin k→K[X]) (z : AdjoinRoot g) :=
  ∑j,p j*term gm u m j.val z

theorem substitution_degree (notOne : g≠1) (up : 0<u) (m A : ℕ) (p : Fin k→K[X])
    (bound : ∀j,(p j).natDegree≤A) (z : AdjoinRoot g) :
    (substitution gm u m p z).natDegree≤A+m*((u-1)*(g.natDegree-1)) := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact natDegree_mul_le.trans (Nat.add_le_add (bound j) (term_degree gm notOne up m j.val z))

theorem substitution_eval (u m : ℕ) (p : Fin k→K[X]) (z : AdjoinRoot g) (a : K) :
    (substitution gm u m p z).eval a=∑j,(p j).eval a*weight u j.val (output gm u m z a) := by
  simp only [substitution,eval_finset_sum,eval_mul,term_eval]

theorem extension_root [Fact (Irreducible g)] (up : 0<u) (fits : k≤u^m)
    (p : Fin k→K[X]) (z : AdjoinRoot g) (identity : substitution gm u m p z=0) :
    (series (fun j=>AdjoinRoot.mk g (p j))).eval z=0 := by
  have reduce:=congrArg (AdjoinRoot.mk g) identity
  simp only [substitution,map_sum,map_mul,map_zero] at reduce
  rw [series_eval]
  simpa only [term_residue gm up (Fin.isLt _ |>.trans_le fits)] using reduce

end Paper7.NormalBarrier.SparseWalshCI.Condenser
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.extension_root
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.substitution_degree

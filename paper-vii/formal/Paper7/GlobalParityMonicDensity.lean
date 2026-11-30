import Paper7.GlobalParityExactDegree
import Paper7.GlobalParityRawSamples

/-! At least one of every 2m equally weighted binary monic coefficient
words is irreducible. The counting map sends an element of exact
degree m to its own minimal polynomial and its root in the field. -/
noncomputable section
namespace Paper7.GlobalParityExactDegree
open Polynomial Finset GlobalParityRawSamples
open NormalBarrier.BinaryModulus NormalBarrier.QuotientRecovery.BinaryBasis
open scoped Classical BigOperators
abbrev Bits (m:ℕ):=Fin m→Bool
def modulus (u:Bits m):Polynomial F:=divisor (packed (fun j=>bitEquiv.symm (u j)))
def successful (m:ℕ):Finset (Bits m):=univ.filter fun u=>Irreducible (modulus u)
def candidate (m:ℕ) (p:Polynomial F):Bits m:=fun j=>bitEquiv (p.coeff j.val)
theorem named (p:Polynomial F) (mon:p.Monic) (degree_:p.natDegree=m):modulus (candidate m p)=p:=by
  simpa only [modulus,candidate,Equiv.symm_apply_apply] using divisor_covers p mon degree_
def zeros (K:Type) [Field K] [Fintype K] [Algebra F K] (p:Polynomial F):Finset K:=univ.filter fun x=>aeval x p=0
theorem zero_count {K:Type} [Field K] [Fintype K] [Algebra F K] (u:Bits m):(zeros K (modulus u)).card≤m:=by
  let p:=modulus u;let f:=p.map (algebraMap F K)
  have mon:p.Monic:=divisor_monic _
  have deg:f.natDegree=m:=(mon.natDegree_map _).trans (divisor_degree _)
  have nz:f≠0:=(mon.map _).ne_zero
  apply le_trans _ deg.le;apply Polynomial.card_le_degree_of_subset_roots
  intro x hx;apply (Polynomial.mem_roots nz).mpr
  change f.eval x=0
  simpa only [f,Polynomial.eval_map,Polynomial.aeval_def] using (mem_filter.mp hx).2
theorem density (m:ℕ) (atleast:2≤m):2^m≤2*m*(successful m).card:=by
  let K:=GaloisField 2 m
  letI :Fintype K:=Fintype.ofFinite _
  have positive:m≠0:=by omega
  have size:Fintype.card K=2^m:=(Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 m positive))
  have enough:=full_size (K:=K) m atleast (GaloisField.finrank 2 positive) size
  let data (x:full K m):Bits m:=candidate m (minpoly F x.val)
  have eq (x:full K m):modulus (data x)=minpoly F x.val:=
    named _ (minpoly.monic (IsIntegral.of_finite F _)) (mem_filter.mp x.property).2
  have hit (x:full K m):data x∈successful m:=mem_filter.mpr ⟨mem_univ _,(eq x).symm ▸ minpoly.irreducible (IsIntegral.of_finite F x.val)⟩
  let tag (x:full K m):Σu:successful m,zeros K (modulus u.val):=
    ⟨⟨data x,hit x⟩,⟨x.val,mem_filter.mpr ⟨mem_univ _,by change aeval x.val (modulus (data x))=0;rw [eq,minpoly.aeval]⟩⟩⟩
  have distinct:Function.Injective tag:=by intro x y h;exact Subtype.ext (congrArg (fun z:Σu:successful m,zeros K (modulus u.val)=>z.2.val) h)
  have used:=Fintype.card_le_of_injective tag distinct
  rw [Fintype.card_coe,Fintype.card_sigma] at used
  have each_:∀u:successful m,Fintype.card (zeros K (modulus u.val))≤m:=fun u=>by rw [Fintype.card_coe];exact zero_count _
  have cards:(∑u:successful m,Fintype.card (zeros K (modulus u.val)))≤(successful m).card*m:=
    (sum_le_sum (fun u _=>each_ u)).trans_eq (by simp)
  have many:2^(m-1)≤(successful m).card*m:=enough.trans (used.trans cards)
  have twice:=Nat.mul_le_mul_right 2 many
  calc 2^m=2^(m-1)*2:=by conv_lhs=>rw [show m=m-1+1 by omega,pow_succ]
       _≤(successful m).card*m*2:=twice
       _=2*m*(successful m).card:=by ring
#print axioms density
end Paper7.GlobalParityExactDegree
end

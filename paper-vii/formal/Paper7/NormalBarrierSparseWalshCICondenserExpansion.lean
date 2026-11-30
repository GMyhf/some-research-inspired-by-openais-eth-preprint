import Paper7.NormalBarrierSparseWalshCICondenserPolynomials
import Paper7.NormalBarrierSparseWalshCICondenserPrimitive

/-! Guruswami--Umans--Vadhan, Theorem 3.3 (Theorem 37 in CI).
The complete set of actual neighbors of any k points expands by
q minus the polynomial collision allowance. The proof interpolates
on the neighbors and counts roots in the residue field. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Condenser
open Polynomial Finset
open scoped Polynomial BigOperators Classical
variable {K : Type*} [Field K] [Fintype K] {g : K[X]} (gm : g.Monic)

def neighbors (u m : ℕ) (S : Finset (AdjoinRoot g)) : Finset (K×(Fin m→K)) :=
  (S×ˢ (univ:Finset K)).image (fun x=>(x.2,output gm u m x.1 x.2))

theorem adjacent (u m : ℕ) (S : Finset (AdjoinRoot g)) (z : AdjoinRoot g) (hz : z∈S) (a : K) :
    (a,output gm u m z a)∈neighbors gm u m S :=
  mem_image.mpr ⟨(z,a),mem_product.mpr ⟨hz,mem_univ a⟩,rfl⟩

theorem small_neighbors (u m A : ℕ) (S : Finset (AdjoinRoot g))
    (short : (neighbors gm u m S).card<S.card*A) :
    ∃p:Fin S.card→K[X], (∃j,p j≠0) ∧ (∀j,(p j).natDegree≤A-1) ∧
      ∀z∈S,∀a:K,(substitution gm u m p z).eval a=0 := by
  let N:=neighbors gm u m S
  let W : ↥N→Fin S.card×Fin A→K := fun z i=>z.val.1^i.2.val*weight u i.1.val z.val.2
  have less : Fintype.card ↥N<Fintype.card (Fin S.card×Fin A) := by simpa [N] using short
  obtain ⟨c,nz,vanish⟩:=interpolate W less
  let p (j : Fin S.card) := series (fun i=>c (j,i))
  refine ⟨p,?_,fun j=>series_deg _,?_⟩
  · by_contra! all_
    apply nz;funext i
    exact congrFun ((series_zero _).mp (all_ i.1)) i.2
  · intro z hz a
    let n : ↥N:=⟨(a,output gm u m z a),adjacent gm u m S z hz a⟩
    have eq:=vanish n
    rw [Fintype.sum_prod_type] at eq
    simpa only [substitution_eval,p,series_eval,Finset.sum_mul,mul_assoc,W,n] using eq

theorem expansion [Fact (Irreducible g)] (gp : 0<g.natDegree) (up : 0<u) (m : ℕ)
    (S : Finset (AdjoinRoot g)) (small : S.card≤u^m) :
    (Fintype.card K-m*((u-1)*(g.natDegree-1)))*S.card≤(neighbors gm u m S).card := by
  let loss:=m*((u-1)*(g.natDegree-1))
  let A:=Fintype.card K-loss
  by_contra! short
  have budget : (neighbors gm u m S).card<S.card*A := by simpa [A,loss,Nat.mul_comm S.card] using short
  obtain ⟨p,nonzero,deg,vanish⟩:=small_neighbors gm u m A S budget
  have Apos : 0<A := by
    by_contra! zero
    have az:A=0:=by omega
    rw [az,mul_zero] at budget
    omega
  have Spos : 0<S.card := by
    by_contra! zero
    have sz:S.card=0:=by omega
    rw [sz,zero_mul] at budget
    omega
  have gne : g≠1 := by intro h;rw [h,natDegree_one] at gp;omega
  have identities (z : ↥S) : substitution gm u m p z.val=0 := by
    apply eval_zero_from_degree _ _ (vanish z.val z.property)
    have bd:=substitution_degree gm gne up m (A-1) p deg z.val
    change (substitution gm u m p z.val).natDegree≤A-1+loss at bd
    dsimp only [A] at Apos bd;omega
  obtain ⟨b,⟨j,valid⟩,all_⟩ := primitive g gp (fun z:↥S=>fun i:Fin S.card=>term gm u m i.val z.val) p nonzero identities
  let R:=series (fun j=>AdjoinRoot.mk g (b j))
  have nz : R≠0 := fun eq=>valid (congrFun ((series_zero _).mp eq) j)
  have many : S.card≤R.natDegree := Polynomial.card_le_degree_of_subset_roots (fun z hz=>
    (Polynomial.mem_roots nz).mpr (extension_root gm up small b z (all_ ⟨z,hz⟩)))
  have few : R.natDegree≤S.card-1:=series_deg _
  omega

end Paper7.NormalBarrier.SparseWalshCI.Condenser
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.expansion

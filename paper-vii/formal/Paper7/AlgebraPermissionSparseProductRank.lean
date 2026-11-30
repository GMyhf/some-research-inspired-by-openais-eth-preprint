import Paper7.AlgebraPermissionSparseProductFeatures
import Paper7.AlgebraPermissionSparseDVRProgram
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Sparse independent integer messages and genuine DVR scalars, through their
actual typed gates, at the sharp common terminal-simplex bound. The scalar
congruences lift to characteristic-zero factorizations on the actual sender
rows. -/
namespace Paper7.SparseProductRank
open Finset SparseProductPoly SparseProductFeatures SparseSchedule SparseRadix FinitePrecision
open TruncatedProbeMenu (Base reduce)
variable {I J X Y:Type} [Fintype I] [DecidableEq I] {S:I→Type}
  [∀i,Fintype (S i)] [∀i,Nonempty (S i)] [∀i,DecidableEq (S i)]
  [Fintype Y] {p:ℕ} {L:List ℕ}
variable {O K:Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Fintype (IsLocalRing.ResidueField O)] [DecidableEq (IsLocalRing.ResidueField O)] {π:O}

theorem dvr (prime:Irreducible π) (φ:O→+*K) (msg:X→(i:I)→S i) (z:∀i,S i→O)
    (raw:J→((i:I)→S i)→O) (inputs:∀j,∃P:Poly O I,∀s,raw j s=eval P (fun i=>z i (s i)))
    (hp:0<p) (F:((i:I)→S i)→Y→SmallBall.DVRWord O p)
    (programs:∀y,SparseDVRProgram.Program π raw L p (fun s=>F s y)):
    ∃M:Matrix X Y O,(∀x y,SparseDVRProgram.red p (M x y)=F (msg x) y) ∧
      Matrix.rank (fun (x:X) (y:Y)=>φ (M x y))≤Amount (Fintype.card I) (Fintype.card (IsLocalRing.ResidueField O)) p L:=by
  classical
  let q:=Fintype.card (IsLocalRing.ResidueField O)
  obtain ⟨A,small,law⟩:=actual (SparseDVRProgram.digits prime) SparseOrdering.dvr prime.ne_zero z raw inputs L p hp
  choose f hf ev using fun y=>SparseDVRProgram.sound prime (programs y)
  choose c hc using fun y=>law (f y) (hf y)
  let U (x:X) (m:Key A q p):=row SparseOrdering.dvr A q p (msg x) m
  let V (m:Key A q p) (y:Y):=c y m
  let M:Matrix X Y O:=fun x y=>∑m,U x m*V m y
  refine ⟨M,?_,?_⟩
  · intro x y
    exact ((SparseDVRProgram.congruent prime p _ _).mpr (hc y (msg x))).symm.trans (ev y (msg x))
  · let B:Matrix X (Key A q p) K:=fun x m=>φ (U x m)
    let C:Matrix (Key A q p) Y K:=fun m y=>φ (V m y)
    have eq_:(fun (x:X) (y:Y)=>φ (M x y))=B*C:=by ext x y;simp [B,C,M,Matrix.mul_apply]
    rw [eq_];exact (Matrix.rank_mul_le_left B C).trans ((Matrix.rank_le_card_width B).trans small)

theorem integer (msg:X→(i:I)→S i) (z:∀i,S i→Base) (raw:J→((i:I)→S i)→ℤ)
    (inputs:∀j,∃P:Poly Base I,∀s,(raw j s:Base)=eval P (fun i=>z i (s i)))
    (hp:0<p) (F:((i:I)→S i)→Y→Word p)
    (programs:∀y,PromisePrecision.Program raw L p (fun s=>F s y)):
    ∃M:Matrix X Y ℤ,(∀x y,(M x y:Word p)=F (msg x) y) ∧
      Matrix.rank (fun (x:X) (y:Y)=>(M x y:ℚ))≤Amount (Fintype.card I) 2 p L:=by
  have nz:(2:Base)≠0:=by simpa using PromisePrecision.two_pow_ne_zero 1
  obtain ⟨A,small,law⟩:=actual SparseRadix.binary SparseOrdering.dyadic nz z _ inputs L p hp
  rw [dyadic_order raw L] at law
  simp only [Fintype.card_fin] at small law
  choose f hf ev using fun y=>PromisePrecision.program_sound (programs y)
  choose c hc using fun y=>law (f y) (hf y)
  let U (x:X) (m:Key A 2 p):ℤ:=(reduce p (row SparseOrdering.dyadic A 2 p (msg x) m)).val
  let V (m:Key A 2 p) (y:Y):ℤ:=(reduce p (c y m)).val
  let M:Matrix X Y ℤ:=fun x y=>∑m,U x m*V m y
  refine ⟨M,?_,?_⟩
  · intro x y
    have z0:=(PromisePrecision.reduce_zero_iff p _).mpr (hc y (msg x))
    rw [map_sub,sub_eq_zero,ev,map_sum] at z0
    simpa only [M,U,V,Int.cast_sum,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,map_mul] using z0.symm
  · let B:Matrix X (Key A 2 p) ℚ:=fun x m=>U x m
    let C:Matrix (Key A 2 p) Y ℚ:=fun m y=>V m y
    have eq_:(fun (x:X) (y:Y)=>(M x y:ℚ))=B*C:=by ext x y;simp [B,C,M,Matrix.mul_apply]
    rw [eq_];exact (Matrix.rank_mul_le_left B C).trans ((Matrix.rank_le_card_width B).trans small)

noncomputable def projection {R:Type} [CommRing R] (j:I):Poly R I:=
  ⟨Unit,inferInstance,fun _=>1,fun _ i=>if i=j then Polynomial.X else 1⟩

theorem projected {R:Type} [CommRing R] (j:I) (x:I→R):eval (projection j) x=x j:=by
  classical
  simp [eval,projection,apply_ite]

theorem coordinates (msg:X→(i:I)→S i) (z:∀i,S i→ℤ) (hp:0<p) (F:((i:I)→S i)→Y→Word p)
    (programs:∀y,PromisePrecision.Program (fun i s=>z i (s i)) L p (fun s=>F s y)):
    ∃M:Matrix X Y ℤ,(∀x y,(M x y:Word p)=F (msg x) y) ∧
      Matrix.rank (fun (x:X) (y:Y)=>(M x y:ℚ))≤Amount (Fintype.card I) 2 p L:=by
  exact integer msg (fun i t=>(z i t:Base)) _ (fun i=>⟨projection i,fun s=>(projected i (fun j=>(z j (s j):Base))).symm⟩) hp F programs

theorem unramified (prime:Irreducible (2:O)) (φ:O→+*K) (msg:X→(i:I)→S i) (z:∀i,S i→O)
    (hp:0<p) (F:((i:I)→S i)→Y→SmallBall.DVRWord O p)
    (programs:∀y,SparseDVRProgram.Program (2:O) (fun i s=>z i (s i)) L p (fun s=>F s y)):
    ∃M:Matrix X Y O,(∀x y,SparseDVRProgram.red p (M x y)=F (msg x) y) ∧
      Matrix.rank (fun (x:X) (y:Y)=>φ (M x y))≤Amount (Fintype.card I) (Fintype.card (IsLocalRing.ResidueField O)) p L:=by
  exact dvr prime φ msg z _ (fun i=>⟨projection i,fun s=>(projected i (fun j=>z j (s j))).symm⟩) hp F programs

#print axioms unramified
#print axioms dvr
#print axioms integer
#print axioms coordinates
end Paper7.SparseProductRank

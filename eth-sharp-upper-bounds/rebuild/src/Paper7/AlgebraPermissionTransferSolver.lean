import Paper7.AlgebraPermissionTransferTables
import Mathlib.Data.Nat.Choose.Bounds

/-! A public executable interpolation solver. Its input is the single
natural h, and the outputs are one common integer denominator and all
integer numerators stored in ordinary arrays. The exact-division
runs return their arithmetic charges as a second component. -/
namespace Paper7.PermissionTransferSolver
open Finset Matrix PermissionTransferRank PermissionTransferIndices PermissionTransferTables
  PermissionGaussianRun PermissionGaussianMinors
open scoped BigOperators

structure Answer (r:ℕ) where
  den:ℤ
  num:Vector ℤ r
  work:ℕ

def solve (h:ℕ):Answer (nrow h):=
  let D:=prepare h
  let G:=gramTable D
  let d:=run (ncol h) G 1
  let cs:=Vector.ofFn (fun j:Fin (ncol h)=>run (ncol h) (replace G D.identity j) 1)
  let xs:=Vector.ofFn fun s:Fin (nrow h)=>(List.ofFn fun j:Fin (ncol h)=>atCell D s j*(cs.get j).1).sum
  ⟨d.1,xs,d.2+(List.ofFn (fun j:Fin (ncol h)=>(cs.get j).2)).sum⟩

theorem vec {α:Type} (f:Fin t→α) (i:Fin t):(Vector.ofFn f).get i=f i:=by simp [Vector.get]

theorem den (h:ℕ):(solve h).den=PermissionTransferCramer.den h:=denominator h

theorem nums (h:ℕ) (i:Fin (nrow h)):(solve h).num.get i=PermissionTransferCramer.num h (axes h i):=by
  simp only [solve,vec,List.sum_ofFn,sample_cell,cofactor]
  exact (order h).sum_comp (fun j=>PermissionTransferCramer.A h (axes h i) j*
    (PermissionTransferCramer.gram h).cramer (PermissionTransferCramer.v h) j)

theorem cost (h:ℕ):(solve h).work≤(ncol h+1)*(5*(ncol h)^3):=by
  let c:=ncol h
  let G:=gramTable (prepare h)
  simp only [solve,vec,List.sum_ofFn]
  have sum_: (∑j:Fin c,(run c (replace G (prepare h).identity j) 1).2)≤c*(5*c^3):=by
    calc _≤∑_j:Fin c,5*c^3:=sum_le_sum (fun j _=>ops c _ 1)
         _=_:=by simp
  have d:=ops c G 1
  change (run c G 1).2+_≤(c+1)*(5*c^3)
  linarith

theorem ncols (h:ℕ):ncol h=(h+3).choose 3:=(Fintype.card_fin _).symm.trans
  ((Fintype.card_congr (order h)).trans (sizes h).2)

theorem nrows (h:ℕ):nrow h=(h+1)^3:=by unfold nrow;ring

theorem polynomial_count (h:ℕ):(solve h).work≤((h+3)^3+1)*(5*((h+3)^3)^3):=by
  have dim:ncol h≤(h+3)^3:=(ncols h).le.trans (Nat.choose_le_pow ..)
  exact (cost h).trans (Nat.mul_le_mul (Nat.add_le_add_right dim 1) (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left dim 3)))

theorem gram_width (h:ℕ):PermissionGaussianWidth.Safe
    (PermissionGaussianWidth.width (ncol h) (PermissionTransferCoefficientHeight.gramBits h))
    (ncol h) (gramTable (prepare h)) 1:=by
  let T:=gramTable (prepare h)
  have B:Height (PermissionGaussianRun.get T) (PermissionTransferCoefficientHeight.gramBits h):=by
    rw [show PermissionGaussianRun.get T=_ from gram_value h]
    exact fun i j=>PermissionTransferCoefficientHeight.gramEntry _ _
  apply PermissionGaussianWidth.safe B _ T 0 1 (by decide);exact initial _

theorem replacement_width (h:ℕ) (j:Fin (ncol h)):PermissionGaussianWidth.Safe
    (PermissionGaussianWidth.width (ncol h) (PermissionTransferCoefficientHeight.gramBits h))
    (ncol h) (replace (gramTable (prepare h)) (prepare h).identity j) 1:=by
  let T:=replace (gramTable (prepare h)) (prepare h).identity j
  have B:Height (PermissionGaussianRun.get T) (PermissionTransferCoefficientHeight.gramBits h):=by
    rw [show PermissionGaussianRun.get T=_ from replaced_value h j]
    exact fun i k=>PermissionTransferCoefficientHeight.replaceEntry _ _ _
  apply PermissionGaussianWidth.safe B _ T 0 1 (by decide);exact initial _

#print axioms nums
#print axioms polynomial_count
#print axioms gram_width
#print axioms replacement_width
end Paper7.PermissionTransferSolver

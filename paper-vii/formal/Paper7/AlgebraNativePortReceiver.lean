import Paper7.AlgebraNativePortGrid
import Paper7.AlgebraNativeOneWayGrowth

/-! The correlated-word obstruction for the actually crossed pairs of
any fixed source coordinate, with independently selected physical copies. -/

namespace Paper7.NativePortGrid

open CopyCuts CorrelatedDegree FinitePrecision PermissionFourDeterminant
open scoped Classical
noncomputable section

variable {N k K m : ℕ} (large : 2≤N) (fit : 4*k≤N)
  (σ : Equiv.Perm (Fin N)) (pick : Fin k→Bool→Fin 3) (rep : Edge N→Fin K)
  (root : Fin N) (cut : Port N K→Bool) (ι : Fin m ↪ Fin k)
  (cross : ∀i,cut (SwitchDigitCNF.pin large fit σ pick rep (ι i) false)≠
    cut (SwitchDigitCNF.pin large fit σ pick rep (ι i) true))

def answer (decision : Bool) (x : Port N K→Bool) : ℕ := sample decision (countCNF root x)

include cross

theorem restricted_rank (I : Type) [Fintype I] (raw : I→(Fin m→Bool)→ℤ)
    (c : ℕ) (L : List ℕ) (decision : Bool)
    (programs : ∀y : Fin m→Bool,Controlled raw c L 1
      (fun x=>(answer root decision (grid large fit σ pick rep cut ι x y) : Word 1))) :
    2^m≤(controlledDegree (Fintype.card I) (max (max 1 c) 1+L.sum) c L.length+
      Fintype.card I).choose (Fintype.card I) := by
  let F : Matrix (Fin m→Bool) (Fin m→Bool) (Word 1) :=
    (Int.castRingHom (Word 1)).mapMatrix (matrix large fit σ pick rep root cut ι decision)
  have det : F.det=1 := by
    change ((Int.castRingHom (Word 1)).mapMatrix _).det=1
    rw [←RingHom.map_det,determinant large fit σ pick rep root cut ι cross,map_one]
  have nonzero : F.det≠0 := by rw [det];change (1:ZMod 2)≠0;decide
  have code (y : Fin m→Bool) : Controlled raw c L 1 (fun x=>F x y) := by
    have eq : (fun x=>F x y)=(fun x=>(answer root decision (grid large fit σ pick rep cut ι x y) : Word 1)) := by
      funext x
      change ((sample decision (countCNF root (grid large fit σ pick rep cut ι x y)) : ℤ) : Word 1)=_
      simp only [Int.cast_natCast,answer]
    rw [eq]
    exact programs y
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
    full_residue raw c L F nonzero code

theorem physical_rank (I : Type) [Fintype I] (message : I→Side cut false→ℤ)
    (c : ℕ) (L : List ℕ) (decision : Bool)
    (programs : ∀y : Side cut true,Controlled message c L 1
      (fun x=>(answer root decision (fill cut x y) : Word 1))) :
    2^m≤(controlledDegree (Fintype.card I) (max (max 1 c) 1+L.sum) c L.length+
      Fintype.card I).choose (Fintype.card I) := by
  apply restricted_rank large fit σ pick rep root cut ι cross I
    (fun i x=>message i (half large fit σ pick rep cut ι false x)) c L decision
  intro y
  have h := (programs (half large fit σ pick rep cut ι true y)).restrict
    (half large fit σ pick rep cut ι false)
  simpa only [assembly] using h

theorem physical_log (I : Type) [Fintype I] (positive : 1≤Fintype.card I)
    (message : I→Side cut false→ℤ) (c : ℕ) (L : List ℕ) (decision : Bool)
    (programs : ∀y : Side cut true,Controlled message c L 1
      (fun x=>(answer root decision (fill cut x y) : Word 1))) :
    m≤(Fintype.card I+1)^(L.length+1)*
      (4+2*c+3*Nat.clog 2 (2+Fintype.card I+(max (max 1 c) 1+L.sum))) := by
  have bound := (physical_rank large fit σ pick rep root cut ι cross I message c L decision programs).trans
    (controlled_rank_logarithm _ _ _ _ positive)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound

theorem nonempty_message (pairs : 1≤m) (I : Type) [Fintype I]
    (message : I→Side cut false→ℤ) (c : ℕ) (L : List ℕ) (decision : Bool)
    (programs : ∀y : Side cut true,Controlled message c L 1
      (fun x=>(answer root decision (fill cut x y) : Word 1))) : 1≤Fintype.card I := by
  by_contra! empty
  have zero : Fintype.card I=0 := by omega
  have bad := physical_rank large fit σ pick rep root cut ι cross I message c L decision programs
  simp only [zero,Nat.choose_zero_right] at bad
  have two : 2≤2^m := by simpa using Nat.pow_le_pow_right (by decide : 1≤2) pairs
  omega

#print axioms restricted_rank
#print axioms physical_rank
#print axioms physical_log

end
end Paper7.NativePortGrid

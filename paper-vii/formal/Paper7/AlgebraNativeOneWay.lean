import Paper7.FinitePrecisionControlledMatrix
import Paper7.FinitePrecisionControlledRestriction
import Paper7.AlgebraPermissionBalancedMinor
import Paper7.AlgebraPermissionBalancedCut

/-! The N9C rank bound on one balanced cut of the actual ordinary
permission CNF. Sender messages depend on the original sender half only;
the receiver has its full original half and arbitrary local constants. -/

namespace Paper7.NativeOneWay

open CorrelatedDegree FinitePrecision CopyCuts HCSwitch PermissionBalancedFour
  PermissionBalancedMinor PermissionFourPhysical PermissionFourDeterminant PermissionBalancedCut

variable {N K : ℕ}

noncomputable def answer (root : Fin N) (copy : Fin K) (d : Bool) (bits : Edge N→Bool) : ℕ :=
  sample d (countCNF root (positivePins copy bits))

theorem original_rank (C : Fin N×Fin N→Bool) (root : Fin N) (copy : Fin K)
    (large : 2≤N) (balanced : Balanced C) :
    ∃(fit : 4*quota N≤N) (σ : Equiv.Perm (Fin N)),
      (∀z,Function.Injective (sideBits (ring fit σ) C z)) ∧
      ∀(I : Type) [Fintype I],
      ∀(message : I→Side C false→ℤ) (c : ℕ) (L : List ℕ) (d : Bool),
      (∀y : Side C true,Controlled message c L 1 (fun x=>(answer root copy d (fill C x y) : Word 1))) →
      2^quota N ≤ (controlledDegree (Fintype.card I) (max (max 1 c) 1+L.sum) c L.length+
        Fintype.card I).choose (Fintype.card I) := by
  classical
  obtain ⟨fit,σ,inject,_,dets,_,_⟩ := PermissionBalancedMinor.original C root copy large balanced
  let T:=ring fit σ
  refine ⟨fit,σ,inject,fun I _ message c L d programs=>?_⟩
  let raw : I→(Fin (quota N)→Bool)→ℤ := fun i x=>message i (sideBits T C false x)
  let F : Matrix (Fin (quota N)→Bool) (Fin (quota N)→Bool) (Word 1) :=
    (Int.castRingHom (Word 1)).mapMatrix (matrix T C root copy d)
  have det : F.det=1 := by
    change ((Int.castRingHom (Word 1)).mapMatrix _).det=1
    rw [←RingHom.map_det,dets d,map_one]
  have nonzero : F.det≠0 := by rw [det];change (1:ZMod 2)≠0;decide
  have hF (y : Fin (quota N)→Bool) : Controlled raw c L 1 (fun x=>F x y) := by
    have h := (programs (sideBits T C true y)).restrict (sideBits T C false)
    have equal : (fun x=>F x y)=(fun x=>(answer root copy d
        (fill C (sideBits T C false x) (sideBits T C true y)) : Word 1)) := by
      funext x
      rw [answer,filled]
      change ((sample d (countCNF root (ports T C copy x y)) : ℕ) : Word 1)=_
      rfl
    rw [equal]
    exact h
  have bound := full_residue raw c L F nonzero hF
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using bound

theorem original (C : Fin N×Fin N→Bool) (root : Fin N) (copy : Fin K)
    (large : 2≤N) (balanced : Balanced C) :
    ∃(fit : 4*quota N≤N) (σ : Equiv.Perm (Fin N)),
      (∀z,Function.Injective (sideBits (ring fit σ) C z)) ∧
      ∀(I : Type) [Fintype I],1≤Fintype.card I →
      ∀(message : I→Side C false→ℤ) (c : ℕ) (L : List ℕ) (d : Bool),
      (∀y : Side C true,Controlled message c L 1 (fun x=>(answer root copy d (fill C x y) : Word 1))) →
      quota N ≤ (Fintype.card I+1)^(L.length+1)*
        (4+2*c+3*Nat.clog 2 (2+Fintype.card I+(max (max 1 c) 1+L.sum))) := by
  obtain ⟨fit,σ,inject,bound⟩ := original_rank C root copy large balanced
  refine ⟨fit,σ,inject,fun I _ hi message c L d programs=>?_⟩
  have power := (bound I message c L d programs).trans (controlled_rank_logarithm _ _ _ _ hi)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp power

theorem nonempty_message (C : Fin N×Fin N→Bool) (root : Fin N) (copy : Fin K)
    (large : 25≤N) (balanced : Balanced C) (I : Type) [Fintype I]
    (message : I→Side C false→ℤ) (c : ℕ) (L : List ℕ) (d : Bool)
    (programs : ∀y : Side C true,Controlled message c L 1
      (fun x=>(answer root copy d (fill C x y) : Word 1))) : 1≤Fintype.card I := by
  by_contra! empty
  have zero : Fintype.card I=0 := by omega
  obtain ⟨_,_,_,bound⟩ := original_rank C root copy (by omega) balanced
  have bad := bound I message c L d programs
  simp only [zero,Nat.choose_zero_right] at bad
  have qpos : 1≤quota N := by unfold quota;omega
  have two : 2≤2^quota N := by simpa using Nat.pow_le_pow_right (by decide : 1≤2) qpos
  omega

theorem dimension_threshold (k h d B q : ℕ)
    (price : k≤(h+1)^(d+1)*B) (large : 2^(q*(d+1))*B<k) : 2^q<h+1 := by
  by_contra! small
  have e := Nat.mul_le_mul_right B (Nat.pow_le_pow_left small (d+1))
  rw [←pow_mul] at e
  omega

#print axioms original
#print axioms nonempty_message
#print axioms dimension_threshold

end Paper7.NativeOneWay

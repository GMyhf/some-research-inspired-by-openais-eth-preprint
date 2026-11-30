import Paper7.FinitePrecisionDenominator
import Paper7.FinitePrecisionProductEvaluation

/-! A single two-point test per block recovers the whole multilinear
contrast coefficient modulo two, for arbitrary polynomial degree and
nonzero dense baselines. -/

namespace Paper7.ProductContraction

open MvPolynomial
open scoped BigOperators

variable {G J R : Type} [Fintype J] [CommRing R]

noncomputable def allBlocks (J : Type) [Fintype J] : J→₀ℕ := Finsupp.equivFunOnFinite.symm (fun _=>1)

@[simp] theorem allBlocks_apply (j : J) : allBlocks J j=1 := rfl

noncomputable def blockMap (block : G→J) (dir : G→R) : MvPolynomial G R→+*MvPolynomial J R :=
  eval₂Hom C (fun i=>C (dir i)*X (block i))

noncomputable def shiftedMap (block : G→J) (base dir : G→R) : MvPolynomial G R→+*MvPolynomial J R :=
  eval₂Hom C (fun i=>C (base i)+C (dir i)*X (block i))

noncomputable def slotValue (block : G→J) (dir : G→R) (P : MvPolynomial G R) : R :=
  coeff (allBlocks J) (blockMap block dir P)

omit [Fintype J] in
theorem shifted_eval (block : G→J) (base dir : G→R) (x : J→R) (P : MvPolynomial G R) :
    eval x (shiftedMap block base dir P)=eval (fun i=>base i+dir i*x (block i)) P := by
  have h : (eval x).comp (shiftedMap block base dir)=eval (fun i=>base i+dir i*x (block i)) := by
    apply MvPolynomial.ringHom_ext <;> intro z <;> simp [shiftedMap]
  exact DFunLike.congr_fun h P

omit [Fintype J] in
theorem reduced_shift (block : G→J) (base dir : G→ℤ) (b : ℕ) (hb : 0<b) (P : MvPolynomial G ℤ) :
    let φ := Int.castRingHom (ZMod 2)
    MvPolynomial.map φ (shiftedMap block (fun i=>2^b*base i) dir P)=
      blockMap block (fun i=>φ (dir i)) (MvPolynomial.map φ P) := by
  let φ := Int.castRingHom (ZMod 2)
  have h2 : (2:ZMod 2)=0 := by decide
  have h2P : (2:MvPolynomial J (ZMod 2))=0 := by
    rw [←map_ofNat (C : ZMod 2→+* MvPolynomial J (ZMod 2)) 2,h2,map_zero]
  have h : (MvPolynomial.map φ).comp (shiftedMap block (fun i=>2^b*base i) dir)=
      (blockMap block (fun i=>φ (dir i))).comp (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext <;> intro z <;> simp [blockMap,shiftedMap,h2P,hb.ne']
  exact DFunLike.congr_fun h P

/-- Correctness on the 2^|J| dense alternatives suffices at the first
nonzero precision b|J|+1, with no degree cap on the lifted registers. -/
theorem binary_contrast (block : G→J) (base alt : G→ℤ) (b p : ℕ) (hb : 0<b)
    (hp : b*Fintype.card J+1≤p) (P Q : MvPolynomial G ℤ)
    (tests : ∀ z : J→Bool,let x := fun i=>(2:ℤ)^b*(if z (block i) then alt i else base i)
      (2:ℤ)^p ∣ eval x P-eval x Q) :
    let φ := Int.castRingHom (ZMod 2)
    let dir := fun i=>φ (alt i-base i)
    slotValue block dir (MvPolynomial.map φ P)=slotValue block dir (MvPolynomial.map φ Q) := by
  classical
  let α := allBlocks J
  let φ := Int.castRingHom (ZMod 2)
  let dir (i:G) := alt i-base i
  let A := shiftedMap block (fun i=>(2:ℤ)^b*base i) dir
  let nodes (j : J) (t : Fin (α j+1)) : ℤ := t.val
  have hui (i : J) (j k : Fin (α i+1)) (h : j≠k) : IsUnit (nodes i j-nodes i k) := by
    have hj : j.val<2 := j.isLt
    have hk : k.val<2 := k.isLt
    have hne : j.val≠k.val := fun e=>h (Fin.ext e)
    have hsign : nodes i j-nodes i k=1 ∨ nodes i j-nodes i k= -1 := by dsimp [nodes];omega
    rcases hsign with hh|hh <;> rw [hh] <;> simp
  have htest (t : (j:J)→Fin (α j+1)) :
      (2:ℤ)^p∣eval (fun j=>(2:ℤ)^b*nodes j (t j)) (A P)-
        eval (fun j=>(2:ℤ)^b*nodes j (t j)) (A Q) := by
    let z (j:J) := decide ((t j).val=1)
    have hh (i:G) : (2:ℤ)^b*base i+dir i*((2:ℤ)^b*nodes (block i) (t (block i)))=
        2^b*(if z (block i) then alt i else base i) := by
      have h2 : (t (block i)).val<2 := (t (block i)).isLt
      by_cases h : (t (block i)).val=1
      · simp [z,h,nodes,dir];ring
      · have hz : (t (block i)).val=0 := by omega
        simp [z,nodes,hz]
    change (2:ℤ)^p∣eval _ (shiftedMap _ _ _ P)-eval _ (shiftedMap _ _ _ Q)
    rw [shifted_eval,shifted_eval]
    simp_rw [hh]
    exact tests z
  have hdiv := ScaledGridTransfer.coefficient_from_separated_box α nodes hui (2:ℤ) (by decide)
    b hb p (by simpa [α] using hp) (A P) (A Q) htest
  have heq : φ ((A P).coeff α)=φ ((A Q).coeff α) := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mpr
    exact Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hdiv)
  have hcc (F:MvPolynomial G ℤ) : φ ((A F).coeff α)=
      slotValue block (fun i=>φ (dir i)) (MvPolynomial.map φ F) := by
    have hr := congrArg (coeff α) (reduced_shift block base dir b hb F)
    exact (MvPolynomial.coeff_map _ _ _).symm.trans hr
  exact (hcc P).symm.trans (heq.trans (hcc Q))

#print axioms reduced_shift
#print axioms binary_contrast

end Paper7.ProductContraction

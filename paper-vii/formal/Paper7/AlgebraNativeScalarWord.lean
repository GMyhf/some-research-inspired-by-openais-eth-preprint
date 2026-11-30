import Paper7.AlgebraNativeFiniteOrder

/-! The constant U,V coordinate of the original coefficient order
returns the exact ordinary integer whenever the declared word fits. -/

namespace Paper7.NativeOrder

open TruncatedProbeMenu NativeCauchy NativeFinite AlgebraCapacity Polynomial
open scoped Polynomial

variable {f : Base[X]} (hf : f.Monic) (hd : 0<f.natDegree) {ell : ℕ} (hl : 0<ell)

theorem basis_zero : (twoBasis hf hd ell) (⟨0,hd⟩,⟨0,hl⟩)=1 := by
  letI : Nontrivial (AdjoinRoot f) := nontrivial_of_ne _ _ (adjoin_of_ne_zero hf hd (one_ne_zero (α:=Base)))
  have u0 : (AdjoinRoot.powerBasisAux' hf) ⟨0,hd⟩=1 := by
    simpa using (AdjoinRoot.powerBasis' hf).basis_eq_pow ⟨0,hd⟩
  have v0 : jetBasis (AdjoinRoot f) ell ⟨0,hl⟩=1 := by
    rw [jetBasis,Module.Basis.reindex_apply]
    simpa using (AdjoinRoot.powerBasis' (monic_X_pow ell : ((X : (AdjoinRoot f)[X])^ell).Monic)).basis_eq_pow
      ⟨0,by change 0<((X : (AdjoinRoot f)[X])^ell).natDegree;simpa only [natDegree_X_pow] using hl⟩
  change (AdjoinRoot.powerBasisAux' hf).smulTower (jetBasis (AdjoinRoot f) ell) (⟨0,hd⟩,⟨0,hl⟩)=1
  rw [Module.Basis.smulTower_apply,u0,v0,one_smul]

theorem scalar_coordinate (n : ℕ) :
    (twoBasis hf hd ell).repr (n : Coeff f ell) (⟨0,hd⟩,⟨0,hl⟩)=(n : Base) := by
  have scalar : (n : Coeff f ell)=(n : Base) • (twoBasis hf hd ell) (⟨0,hd⟩,⟨0,hl⟩) := by
    rw [basis_zero hf hd hl]
    simp [Algebra.smul_def]
  rw [scalar,map_smul,Finsupp.smul_apply,Module.Basis.repr_self]
  simp

theorem scalar_word (n w : ℕ) :
    coord (twoBasis hf hd ell) w (NativeWords.reduce (Coeff f ell) w (n : Coeff f ell))
      (⟨0,hd⟩,⟨0,hl⟩)=(n : FinitePrecision.Word w) := by
  rw [coord_reduce,scalar_coordinate hf hd hl,map_natCast]

theorem scalar_exact (n w : ℕ) (fits : n<2^w) :
    (coord (twoBasis hf hd ell) w (NativeWords.reduce (Coeff f ell) w (n : Coeff f ell))
      (⟨0,hd⟩,⟨0,hl⟩)).val=n := by
  rw [scalar_word hf hd hl,ZMod.val_natCast,Nat.mod_eq_of_lt fits]

#print axioms basis_zero
#print axioms scalar_exact

end Paper7.NativeOrder

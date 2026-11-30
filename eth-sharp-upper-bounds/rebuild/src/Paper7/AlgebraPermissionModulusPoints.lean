import Paper7.AlgebraPermissionModulusLift
import Paper7.AlgebraPermissionJetRingRegisters

/-! All interpolation residues, indexed by their real binary index.
The integer 0/1 power-basis lifts map bijectively onto the full
residue field, so any two different indices are separated there. -/
namespace Paper7.PermissionModulusPoints
open Polynomial PermissionModulusWords PermissionCoordinateUnramified PermissionModulusLift
  NativeWords AlgebraCapacity FinitePrecision QuadraticVerifier.RankReduction.Tape
open scoped Polynomial BigOperators
noncomputable def poly (e a:ℕ):TruncatedProbeMenu.Base[X]:=
  ∑i:Fin e,C (PermissionModulusLift.scalar (a.testBit i.val))*X^i.val
theorem mapped (e a:ℕ):(poly e a).map red=plain e a:=by
  rw [poly,Polynomial.map_sum];unfold plain NormalBarrier.BinaryModulus.fromFn
  apply Finset.sum_congr rfl;intro i _
  simp only [C_mul_X_pow_eq_monomial,Polynomial.map_monomial,reduce_scalar,mask]
noncomputable def point (f:TruncatedProbeMenu.Base[X]) (e a:ℕ):AdjoinRoot f:=AdjoinRoot.mk f (poly e a)
noncomputable def residuePoint (f:TruncatedProbeMenu.Base[X]) (e:ℕ) (i:Fin (2^e)):Residue f:=reduced f (point f e i.val)
theorem value (f:TruncatedProbeMenu.Base[X]) (e:ℕ) (i:Fin (2^e)):
    residuePoint f e i=AdjoinRoot.mk (f.map red) (plain e i.val):=by
  unfold residuePoint point reduced;rw [adjoinMap_mk,mapped]
theorem plain_injective (e:ℕ):Function.Injective (fun i:Fin (2^e)=>plain e i.val):=by
  intro i j eq;apply Fin.ext;apply Nat.eq_of_testBit_eq;intro k
  by_cases lo:k<e
  · have a:=congrArg (fun p:NormalBarrier.BinaryModulus.P=>bit (p.coeff k)) eq
    simpa only [bit_coeff,if_pos lo] using a
  · have top:2^e≤2^k:=Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt lo)
    rw [Nat.testBit_lt_two_pow (i.isLt.trans_le top),Nat.testBit_lt_two_pow (j.isLt.trans_le top)]
theorem injective (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (e:ℕ) (deg:f.natDegree=e):
    Function.Injective (residuePoint f e):=by
  let g:=f.map red;let gm:g.Monic:=hm.map red
  have d:g.degree=(e:WithBot ℕ):=by rw [degree_eq_natDegree gm.ne_zero,show g.natDegree=f.natDegree from hm.natDegree_map red,deg]
  have reduced_ (i:Fin (2^e)):(plain e i.val)%ₘg=plain e i.val:=by
    apply (modByMonic_eq_self_iff gm).mpr;rw [d];exact NormalBarrier.BinaryModulus.fromFn_degree_lt _
  intro i j eq;rw [value,value] at eq
  have got:=congrArg (AdjoinRoot.modByMonicHom gm) eq
  change AdjoinRoot.modByMonicHom gm (AdjoinRoot.mk g (plain e i.val))=AdjoinRoot.modByMonicHom gm (AdjoinRoot.mk g (plain e j.val)) at got
  rw [AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk,reduced_,reduced_] at got
  exact plain_injective e got
theorem all_ (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (e:ℕ) (deg:f.natDegree=e):
    Function.Bijective (residuePoint f e):=by
  letI:Fintype (Residue f):=finite_ f hm
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨injective f hm e deg,?_⟩
  rw [Fintype.card_fin,card f hm,deg]
#print axioms all_
end Paper7.PermissionModulusPoints

import Paper7.FourCloneMomentReadLift
import Paper7.AlgebraFrozenOrder

/-! Directly read the constant coordinate of the original
coefficient representation (Z/2^p)[U,V]/(f,V). Scalar answers in
these genuine words recover their natural integer inside the
certified range. -/
noncomputable section
namespace Paper7.FourCloneMoment.NativeWord
open Polynomial FinitePrecision AlgebraCapacity
open scoped Polynomial
theorem constant {S:Type} [CommRing S] {f:S[X]} (hf:f.Monic) (hd:0<f.natDegree) (c:S):
    quotientCoeff hf 0 (AdjoinRoot.of f c)=c:=by
  nontriviality S
  change ((AdjoinRoot.modByMonicHom hf) (AdjoinRoot.mk f (C c))).coeff 0=c
  rw [AdjoinRoot.modByMonicHom_mk,(Polynomial.modByMonic_eq_self_iff hf).mpr
    (Polynomial.degree_lt_degree (by simpa using hd: (C c).natDegree<f.natDegree))]
  simp
def Root {p:ℕ} (f:(Word p)[X]):=Jet (AdjoinRoot f) 1
instance {p:ℕ} (f:(Word p)[X]):CommRing (Root f):=inferInstanceAs (CommRing (Jet (AdjoinRoot f) 1))
def lift {p:ℕ} (f:(Word p)[X]):TruncatedProbeMenu.Base→+*Root f:=
  (AdjoinRoot.of ((X:(AdjoinRoot f)[X])^1)).comp ((AdjoinRoot.of f).comp (TruncatedProbeMenu.reduce p))
def read {p:ℕ} {f:(Word p)[X]} (hf:f.Monic) (z:Root f):ℕ:=(NativeOrder.uv hf 1 0 0 z).val
theorem scalar {p:ℕ} {f:(Word p)[X]} (hf:f.Monic) (hd:0<f.natDegree) (n:ℕ):read hf (n:Root f)=(n:Word p).val:=by
  have nontriv:Nontrivial (AdjoinRoot f):=by
    by_contra! no
    haveI:Subsingleton (AdjoinRoot f):=no
    have z:=constant hf hd (0:Word p);have o:=constant hf hd (1:Word p)
    have eq_:(0:Word p)=1:=z.symm.trans ((congrArg (quotientCoeff hf 0) (Subsingleton.elim _ _)).trans o)
    haveI:Subsingleton (Word p):=subsingleton_of_zero_eq_one eq_
    have zero:f=0:=Subsingleton.elim _ _
    simp [zero] at hd
  letI:=nontriv
  have outer:0<((X:(AdjoinRoot f)[X])^1).natDegree:=by simp
  have z:(n:Root f)=AdjoinRoot.of ((X:(AdjoinRoot f)[X])^1) (AdjoinRoot.of f (n:Word p)):=by simp only [map_natCast]
  rw [read,z,NativeOrder.uv,constant (monic_X_pow _) outer,constant hf hd]
theorem exact {p:ℕ} {f:(Word p)[X]} (hf:f.Monic) (hd:0<f.natDegree) (n:ℕ) (room:n<2^p):
    read hf (n:Root f)=n:=by rw [scalar hf hd,ZMod.val_natCast,Nat.mod_eq_of_lt room]
end Paper7.FourCloneMoment.NativeWord
#print axioms Paper7.FourCloneMoment.NativeWord.exact

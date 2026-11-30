import Paper7.NativeMersennePolynomial
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Nat.Choose.Bounds

/-! Weak compositions are distinct original exponent addresses. Labelled
column copies are recovered from each histogram, with the exact stars
and bars cardinality and explicit exponential bounds. -/
noncomputable section
namespace Paper7.NativeMersenne
open Finset Equiv
open scoped BigOperators

def AddressOf (Z:Type*) (k:ℕ):={β:Z→₀ℕ // β.degree=k}

def addresses (Z:Type*) [DecidableEq Z] (k:ℕ):Sym Z k≃AddressOf Z k where
  toFun β:=⟨β.val.toFinsupp,by change β.val.toFinsupp.sum (fun _=>id)=k;rw [Multiset.toFinsupp_sum_eq,β.property]⟩
  invFun β:=⟨β.val.toMultiset,by rw [Finsupp.card_toMultiset];exact β.property⟩
  left_inv β:=Subtype.ext (Multiset.toFinsupp_toMultiset _)
  right_inv β:=Subtype.ext (Finsupp.toMultiset_toFinsupp _)

noncomputable instance addrFintype (Z:Type*) [Fintype Z] [DecidableEq Z] (k:ℕ):Fintype (AddressOf Z k):=
  Fintype.ofEquiv _ (addresses Z k)

def slotsFor {Z:Type*} [Fintype Z] {k:ℕ} (v:AddressOf Z k):Fin k≃(b:Z)×Fin (v.val b):=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_sigma];simp only [Fintype.card_fin]
                            exact v.property.symm.trans (Finsupp.degree_eq_sum _))

def labelFor {Z:Type*} [Fintype Z] {k:ℕ} (v:AddressOf Z k) (i:Fin k):Z:=(slotsFor v i).1

theorem realizes {Z:Type*} [Fintype Z] [DecidableEq Z] {k:ℕ} (v:AddressOf Z k):
    histogram (labelFor v)=v.val:=by
  classical
  ext b;rw [histogram_count,countOf]
  let e:=slotsFor v
  let sub: FiberOf (labelFor v) b ≃ {z:(h:Z)×Fin (v.val h) // z.1=b}:=
    e.subtypeEquiv (fun _=>Iff.rfl)
  let out:{z:(h:Z)×Fin (v.val h) // z.1=b} ≃ Fin (v.val b):=
    {toFun:=fun z=>Fin.cast (congrArg v.val z.property) z.val.2,
     invFun:=fun t=>⟨⟨b,t⟩,rfl⟩,
     left_inv:=by rintro ⟨⟨c,q⟩,rfl⟩;rfl,
     right_inv:=fun _=>rfl}
  exact (Fintype.card_congr (sub.trans out)).trans (Fintype.card_fin _)

theorem count_ (k:ℕ):Fintype.card (AddressOf (Fin (2*k)) k)=(3*k-1).choose k:=by
  rw [←Fintype.card_congr (addresses (Fin (2*k)) k),Sym.card_sym_eq_choose,Fintype.card_fin,
    show 2*k+k=3*k by omega]

theorem double_choose (n:ℕ):2^n≤(2*n).choose n:=by
  induction n with
  | zero=>decide
  | succ n ih=>
    rw [pow_succ,show 2*(n+1)=(2*n+1)+1 by omega,Nat.choose_succ_succ]
    have x:(2*n).choose n≤(2*n+1).choose n:=Nat.choose_le_succ _ _
    have symm:(2*n+1).choose (n+1)=(2*n+1).choose n:=by
      rw [←Nat.choose_symm (show n≤2*n+1 by omega),show 2*n+1-n=n+1 by omega]
    change 2^n*2≤(2*n+1).choose n+(2*n+1).choose (n+1)
    rw [symm];omega

theorem count_bounds (k:ℕ) (hk:0<k):
    2^k≤Fintype.card (AddressOf (Fin (2*k)) k) ∧ Fintype.card (AddressOf (Fin (2*k)) k)≤2^(3*k-1):=by
  rw [count_];exact ⟨(double_choose k).trans (Nat.choose_le_choose _ (by omega)),Nat.choose_le_two_pow ..⟩

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.count_bounds
#print axioms Paper7.NativeMersenne.realizes

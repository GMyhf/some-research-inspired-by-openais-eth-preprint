import Paper7.NormalBarrierBinaryPathTrial
import Paper7.NormalBarrierOwnedGraphSource
import Paper7.NormalBarrierOwnedProbability

/-! A witness copy is justified by the actual original accepting local row.
Private extensions are summed in characteristic two before the public path
is attached. No bound on the number of private bits is used. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath
open Fingerprint StatePath LiteralBasis QuadraticVerifier
open RankReduction.Tape (bit)
open scoped BigOperators Classical

variable {E S:Type} [Fintype E] [Fintype S] [DecidableEq S] {w:ℕ}
structure Outlet (H:OwnedLocals.Model E S w) where
  wire:Fin w→E
  side:Fin w→Bool
  owner:∀i,H.endpt (wire i) (side i)=H.owner i
  visible:∀i (σ:E→Bool) η,H.table (H.owner i) (localBit H.endpt σ (H.owner i)) η=true→
      H.bit (H.owner i) i (localBit H.endpt σ (H.owner i)) η=σ (wire i)
def parity (H:OwnedLocals.Model E S w) (s:S) (p:Local H.endpt s):Bit:=
  ∑η:Fin (H.hidden s)→Bool,if H.table s p η then 1 else 0
def Outlet.host {H:OwnedLocals.Model E S w} (q:Outlet H):Host E S w where
  endpt:=H.endpt
  table s p:=bit (parity H s p)
  wire:=q.wire
  side:=q.side

variable {K':Type} [Field K'] [Algebra Bit K'] [CharP K' 2]
omit [CharP K' 2] in
theorem liftBit (a:Bit):(if bit a then (1:K') else 0)=algebraMap Bit K' a:=by
  rcases field_zero_or_one a with h|h <;>subst a <;>simp [bit]
omit [Fintype E] [Fintype S] [DecidableEq S] [CharP K' 2] in
theorem parityValue (H:OwnedLocals.Model E S w) (s:S) (p:Local H.endpt s):
    (if bit (parity H s p) then (1:K') else 0)=∑η,if H.table s p η then 1 else 0:=by
  rw [liftBit,parity,map_sum]
  apply Finset.sum_congr rfl;intro i _
  cases H.table s p i <;>simp
def localProduct {H:OwnedLocals.Model E S w} (q:Outlet H) (z:Fin w→K') (s:S) (σ:E→Bool):K':=
  ∏i∈Finset.univ.filter (fun i=>H.owner i=s),if σ (q.wire i) then z i else 1

omit [Fintype E] [Fintype S] [CharP K' 2] in
theorem sourceRow {H:OwnedLocals.Model E S w} (q:Outlet H) (z:Fin w→K') (s:S) (σ:E→Bool):
    OwnedLocals.entry H z s (localBit H.endpt σ s)=
      (if bit (parity H s (localBit H.endpt σ s)) then 1 else 0)*localProduct q z s σ:=by
  rw [parityValue,Finset.sum_mul,OwnedLocals.entry]
  apply Finset.sum_congr rfl;intro η _
  by_cases yes:H.table s (localBit H.endpt σ s) η=true
  · simp only [OwnedLocals.term,yes,if_true,one_mul]
    rw [Finset.prod_coe_sort (Finset.univ.filter (fun i:Fin w=>H.owner i=s))
      (fun i=>if H.bit s i (localBit H.endpt σ s) η then z i else 1)]
    apply Finset.prod_congr rfl
    intro i hi;have own: H.owner i=s:=(Finset.mem_filter.mp hi).2
    subst s;rw [q.visible i σ η yes]
  · have no:=Bool.eq_false_iff.mpr yes
    simp only [OwnedLocals.term,no,Bool.false_eq_true,if_false,zero_mul]

omit [Fintype E] [Fintype S] [CharP K' 2] in
theorem hostRow {H:OwnedLocals.Model E S w} (q:Outlet H) (z:Fin w→K') (s:S) (σ:E→Bool):
    Fingerprint.entry q.host z s (localBit H.endpt σ s)=OwnedLocals.entry H z s (localBit H.endpt σ s):=by
  rw [sourceRow q z s σ,Fingerprint.entry]
  apply congrArg (fun a:K'=>(if bit (parity H s (localBit H.endpt σ s)) then 1 else 0)*a)
  change (∏i:(Finset.univ.filter (fun i=>H.endpt (q.wire i) (q.side i)=s):Finset (Fin w)),if σ (q.wire i.val) then z i.val else 1)=_
  rw [Finset.prod_coe_sort (Finset.univ.filter (fun i:Fin w=>H.endpt (q.wire i) (q.side i)=s))
    (fun i=>if σ (q.wire i) then z i else 1)]
  unfold localProduct
  simp only [q.owner]
omit [CharP K' 2] in
theorem embedded {H:OwnedLocals.Model E S w} (q:Outlet H) (z:Fin w→K'):
    Fingerprint.contract q.host z=OwnedLocals.contract H z:=by
  unfold Fingerprint.contract OwnedLocals.contract
  apply Finset.sum_congr (by ext;simp);intro σ _
  apply Finset.prod_congr (by ext;simp);intro s _;exact hostRow q z s σ

theorem original_subdivision {H:OwnedLocals.Model E S w} (q:Outlet H) (separate:Function.Injective q.wire) (seed:Seed w):
    NativeNetwork.contraction (subdivided (graph q.host seed))=dual (B w) seed.2 (OwnedLocals.contract H seed.1):=
  (subdivided_root q.host separate seed).trans (congrArg (dual (B w) seed.2) (embedded q seed.1))
theorem original_polynomial {H:OwnedLocals.Model E S w} (q:Outlet H) (separate:Function.Injective q.wire)
    (W:Finset (Finset (Fin w))) (odd:∀A∈W,Odd (OwnedLocals.extensions H A).card)
    (no:∀A∉W,(OwnedLocals.extensions H A).card=0) (seed:Seed w):
    NativeNetwork.contraction (subdivided (graph q.host seed))=dual (B w) seed.2 (MvPolynomial.eval seed.1 (Fingerprint.polynomial W)):=by
  rw [original_subdivision q separate,OwnedLocals.fingerprint H W odd no]

abbrev OriginalOutlets (a:ExtensionNetwork.Source):=Outlet a.model

end Paper7.NormalBarrier.BinaryPath
#print axioms Paper7.NormalBarrier.BinaryPath.embedded
#print axioms Paper7.NormalBarrier.BinaryPath.original_polynomial

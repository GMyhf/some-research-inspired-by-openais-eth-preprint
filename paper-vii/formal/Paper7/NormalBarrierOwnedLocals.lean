import Paper7.NormalBarrierFingerprint
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Witness coordinates may be private to a source factor.  Their
unique owner need not inject into the edge set.  The original port
graph is unchanged; each actual entry sums its weighted private
assignments before the graph contracts. -/
noncomputable section
namespace Paper7.NormalBarrier.OwnedLocals
open scoped BigOperators Classical
open Fingerprint
variable {E S K : Type*} [Fintype E] [Fintype S] [DecidableEq S]

structure Model (E S : Type*) (w : ℕ) where
  endpt : E→Bool→S
  hidden : S→ℕ
  table : (s:S)→Local endpt s→(Fin (hidden s)→Bool)→Bool
  owner : Fin w→S
  bit : (s:S)→Fin w→Local endpt s→(Fin (hidden s)→Bool)→Bool

abbrev Private {w : ℕ} (H : Model E S w) := (s:S)→Fin (H.hidden s)→Bool
abbrev World {w : ℕ} (H : Model E S w) := (E→Bool)×Private H
def label {w : ℕ} (H : Model E S w) (x : World H) : Finset (Fin w) :=
  Finset.univ.filter (fun i=>H.bit (H.owner i) i (localBit H.endpt x.1 (H.owner i)) (x.2 (H.owner i))=true)
def good {w : ℕ} (H : Model E S w) (x : World H) : Prop :=
  ∀s,H.table s (localBit H.endpt x.1 s) (x.2 s)=true

variable [CommRing K]
def term {w : ℕ} (H : Model E S w) (z : Fin w→K) (s:S)
    (ports:Local H.endpt s) (bits_:Fin (H.hidden s)→Bool) : K :=
  (if H.table s ports bits_ then 1 else 0)*
    ∏i : (Finset.univ.filter (fun i=>H.owner i=s) : Finset (Fin w)),
      if H.bit s i.val ports bits_ then z i.val else 1
def entry {w : ℕ} (H : Model E S w) (z : Fin w→K) (s:S) (ports:Local H.endpt s) : K :=
  ∑bits_:Fin (H.hidden s)→Bool,term H z s ports bits_
def contract {w : ℕ} (H : Model E S w) (z : Fin w→K) : K :=
  ∑y:E→Bool,∏s,entry H z s (localBit H.endpt y s)

omit [Fintype E] in
theorem assignment {w : ℕ} (H : Model E S w) (z : Fin w→K) (x : World H) :
    (∏s,term H z s (localBit H.endpt x.1 s) (x.2 s))=
      if good H x then ∏i∈label H x,z i else 0 := by
  classical
  have general (s:S) (i:Fin w) (h:H.owner i=s) :
      H.bit s i (localBit H.endpt x.1 s) (x.2 s)=
      H.bit (H.owner i) i (localBit H.endpt x.1 (H.owner i)) (x.2 (H.owner i)) := by
    subst s;rfl
  have at_ (s:S) (i:(Finset.univ.filter (fun i=>H.owner i=s) : Finset (Fin w))) :=
    general s i.val (Finset.mem_filter.mp i.property).2
  simp only [term,at_,Finset.prod_mul_distrib,Fintype.prod_boole]
  have owned (s:S) :
      (∏i:(Finset.univ.filter (fun i=>H.owner i=s):Finset (Fin w)),
        if H.bit (H.owner i) i.val (localBit H.endpt x.1 (H.owner i)) (x.2 (H.owner i)) then z i.val else 1)=
      ∏i∈Finset.univ.filter (fun i=>H.owner i=s),
        if H.bit (H.owner i) i (localBit H.endpt x.1 (H.owner i)) (x.2 (H.owner i)) then z i else 1 :=
    Finset.prod_coe_sort (Finset.univ.filter (fun i=>H.owner i=s))
      (fun i=>if H.bit (H.owner i) i (localBit H.endpt x.1 (H.owner i)) (x.2 (H.owner i)) then z i else 1)
  simp_rw [owned]
  rw [Finset.prod_fiberwise_of_maps_to (g:=H.owner) (fun _ _=>Finset.mem_univ _),←Finset.prod_filter]
  by_cases h:good H x <;>simp [good,label] at *

theorem expanded {w : ℕ} (H : Model E S w) (z : Fin w→K) :
    contract H z=∑x:World H,if good H x then ∏i∈label H x,z i else 0 := by
  classical
  unfold contract entry
  simp_rw [Fintype.prod_sum]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro y _
  apply Finset.sum_congr rfl;intro x _
  exact assignment H z (y,x)

def extensions {w : ℕ} (H : Model E S w) (A : Finset (Fin w)) : Finset (World H) := by
  classical exact Finset.univ.filter (fun x=>good H x ∧ label H x=A)

theorem grouped {w : ℕ} (H : Model E S w) (z : Fin w→K) :
    contract H z=∑A:Finset (Fin w),((extensions H A).card:K)*∏i∈A,z i := by
  classical
  rw [expanded]
  simp only [←Finset.sum_filter]
  let live:=Finset.univ.filter (good H)
  change (∑x∈live,∏i∈label H x,z i)=_
  rw [←Finset.sum_fiberwise_of_maps_to (fun x (_:x∈live)=>Finset.mem_univ (label H x))]
  apply Finset.sum_congr rfl;intro A _
  have fibers:live.filter (fun x=>label H x=A)=extensions H A:=by ext x;simp [live,extensions]
  rw [fibers]
  calc
    _ =∑_x∈extensions H A,∏i∈A,z i := by
      apply Finset.sum_congr rfl;intro x hx;rw [(Finset.mem_filter.mp hx).2.2]
    _ =_ := by simp

theorem fingerprint [CharP K 2] {w : ℕ} (H : Model E S w) (W : Finset (Finset (Fin w)))
    (odd:∀A∈W,Odd (extensions H A).card) (reject:∀A∉W,(extensions H A).card=0) (z:Fin w→K) :
    contract H z=MvPolynomial.eval z (Fingerprint.polynomial W) := by
  classical
  rw [grouped]
  simp only [Fingerprint.polynomial,map_sum,map_prod,MvPolynomial.eval_X]
  rw [←Finset.sum_filter_add_sum_filter_not Finset.univ (fun A=>A∈W)]
  rw [show Finset.univ.filter (fun A=>A∈W)=W by ext A;simp]
  have no : ∑A∈Finset.univ.filter (fun A=>A∉W),((extensions H A).card:K)*∏i∈A,z i=0 := by
    apply Finset.sum_eq_zero;intro A h;simp [reject A (Finset.mem_filter.mp h).2]
  rw [no,add_zero]
  apply Finset.sum_congr rfl;intro A h
  obtain ⟨m,eq⟩:=odd A h
  rw [eq];push_cast
  have two:(2:K)=0:=by exact_mod_cast CharP.cast_eq_zero K 2
  simp [two]

end Paper7.NormalBarrier.OwnedLocals
#print axioms Paper7.NormalBarrier.OwnedLocals.expanded
#print axioms Paper7.NormalBarrier.OwnedLocals.fingerprint

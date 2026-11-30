import Paper7.AlgebraPermissionAtomicLiterals
import Paper7.AlgebraPermissionAtomicNecessity

/-! Exact construction of a scaled arbitrary analysis monomial, using
a canonical finite word carry over the sum of its actual missing high bits. -/
namespace Paper7.AtomicCarry
open Finset AtomicSpan AtomicArithmetic AtomicHistory AtomicProgram AtomicLiterals AtomicNecessity FinitePrecision
variable {I:Type} [DecidableEq I] {w:I→ℕ} {c:ℕ} {D:Set (Cube w)} {L:List ℕ}

theorem difference {f g:Cube w→ℕ} (hf:Ready c D L f) (hg:Ready c D L g) (le:∀x,g x≤f x):
    Ready c D L (fun x=>f x-g x):=by
  intro p hp;apply ((hf p hp).sub (hg p hp)).agree
  intro x _;exact (Nat.cast_sub (le x)).symm

theorem sum {J:Type} (s:Finset J) (f:J→Cube w→ℕ) (hf:∀u∈s,Ready c D L (f u)):
    Ready c D L (fun x=>∑u∈s,f u x):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using AtomicLiterals.constant (c:=c) (D:=D) (L:=L) 0
  | @insert i s hi ih=>
    simp only [Finset.sum_insert hi]
    exact plus (hf i (by simp)) (ih (fun j hj=>hf j (by simp [hj])))

theorem prod {J:Type} (s:Finset J) (f:J→Cube w→ℕ) (hf:∀u∈s,Ready c D L (f u)):
    Ready c D L (fun x=>∏u∈s,f u x):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using AtomicLiterals.constant (c:=c) (D:=D) (L:=L) 1
  | @insert i s hi ih=>
    simp only [Finset.prod_insert hi]
    exact times (hf i (by simp)) (ih (fun j hj=>hf j (by simp [hj])))

def high (A c:ℕ) (s:Finset (Bit w)):=s.filter (fun b=>A+max 1 c≤ idx b)
def low_ (A c:ℕ) (s:Finset (Bit w)):=s.filter (fun b=>idx b<A+max 1 c)
def deficit (A c:ℕ) (s x:Cube w):ℕ:=∑b∈s,if b∈x then 0 else weight (idx b) A c

theorem feasible (A c:ℕ) (s x:Cube w):deficit A c s x≤mass (weights idx A c) s:=by
  apply sum_le_sum
  intro b _
  by_cases h:b∈x <;> simp [h,weights]

theorem complete (A c:ℕ) (s x:Cube w):deficit A c s x=0 ↔ high A c s⊆x:=by
  constructor
  · intro hz b hb
    obtain ⟨hs,hi⟩:=mem_filter.mp hb
    by_contra absent
    have le: (if b∈x then 0 else weight (idx b) A c)≤deficit A c s x:=
      single_le_sum (fun i _=>Nat.zero_le (if i∈x then 0 else weight (idx i) A c)) hs
    simp [absent,weight,hi,hz] at le
  · intro all_
    apply sum_eq_zero
    intro b hb
    by_cases hi:A+max 1 c≤ idx b
    · simp [all_ (mem_filter.mpr ⟨hb,hi⟩)]
    · simp [weight,hi]

theorem def_ready (s:Cube w):Ready c D L (deficit L.sum c s):=by
  apply sum
  intro b _
  by_cases hi:L.sum+max 1 c≤ idx b
  · let n:=2^(idx b-L.sum)
    have hs:=weighted (c:=c) (D:=D) L b
    have r:Ready c D L (fun x=>n-n*(flag {b} x).toNat):=
      difference (AtomicLiterals.constant n) hs (fun x=>by cases flag {b} x <;> simp)
    convert r using 1
    funext x
    by_cases mem:b∈x <;> simp [weight,hi,n,flag,mem]
  · simpa only [weight,if_neg hi,ite_self] using AtomicLiterals.constant (c:=c) (D:=D) (L:=L) 0

theorem high_ready (s:Cube w):Ready c D L (fun x=>if high L.sum c s⊆x then 2^mu L.sum c s else 0):=by
  let M:=2^mu L.sum c s
  let d:=deficit L.sum c s
  have room (x:Cube w):d x≤M:=(feasible ..).trans (Nat.le_pow_clog (by decide:1<2) _)
  have res:Ready c D L (fun x=>M-d x):=difference (AtomicLiterals.constant M) (def_ready s) room
  have carry_:=difference res (residue res (mu L.sum c s)) (fun x=>Nat.mod_le _ _)
  convert carry_ using 1
  funext x
  by_cases h:high L.sum c s⊆x
  · have z:d x=0:=(complete ..).mpr h
    simp [h,z,M]
  · have z:d x≠0:=fun hz=>h ((complete ..).mp hz)
    have lo:M-d x<M:=by have:=room x;omega
    rw [if_neg h]
    change 0=M-d x-(M-d x)%M
    rw [Nat.mod_eq_of_lt lo,Nat.sub_self]

theorem low_ready (s:Cube w):Ready c D L (fun x=>(flag (low_ L.sum c s) x).toNat):=by
  let T:=low_ L.sum c s
  have r:=prod (c:=c) (D:=D) (L:=L) T (fun b x=>(flag {b} x).toNat)
    (fun b hb=>AtomicLiterals.low b (mem_filter.mp hb).2)
  convert r using 1
  funext x
  by_cases all_:T⊆x
  · have each (b:Bit w) (hb:b∈T):(flag {b} x).toNat=1:=by simp [flag,all_ hb]
    simpa only [flag,show low_ L.sum c s=T from rfl,decide_eq_true all_,Bool.toNat_true] using (prod_eq_one each).symm
  · obtain ⟨b,hb,absent⟩:=Finset.not_subset.mp all_
    have z:(flag {b} x).toNat=0:=by simp [flag,absent]
    simpa only [flag,show low_ L.sum c s=T from rfl,decide_eq_false all_,Bool.toNat_false] using (prod_eq_zero hb z).symm

theorem monomial (s:Cube w):Ready c D L (fun x=>2^mu L.sum c s*(flag s x).toNat):=by
  convert times (high_ready (c:=c) (D:=D) (L:=L) s) (low_ready s) using 1
  funext x
  have whole:high L.sum c s⊆x ∧ low_ L.sum c s⊆x ↔ s⊆x:=by
    constructor
    · intro h b hb
      rcases le_or_gt (L.sum+max 1 c) (idx b) with l|r
      · exact h.1 (mem_filter.mpr ⟨hb,l⟩)
      · exact h.2 (mem_filter.mpr ⟨hb,r⟩)
    · intro h;exact ⟨fun _ hb=>h (mem_filter.mp hb).1,fun _ hb=>h (mem_filter.mp hb).1⟩
  by_cases high_:high L.sum c s⊆x <;> by_cases low_:low_ L.sum c s⊆x <;>
    simp [flag,←whole,high_,low_]

#print axioms complete
#print axioms monomial
end Paper7.AtomicCarry

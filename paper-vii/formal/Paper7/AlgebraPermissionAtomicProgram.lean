import Paper7.AlgebraPermissionAtomicArithmetic
import Paper7.WordSimulationPrimitives

/-! Atomic inputs enter only at their native widths. On a path, units and
exact divisions are checked on the inputs that actually reach the instruction.
Every binary branch inspects a permitted bit of an actual computed word. -/
namespace Paper7.AtomicProgram
open FinitePrecision Finset AtomicSpan AtomicBits AtomicArithmetic
variable {I:Type} [DecidableEq I] (w:I→ℕ)
abbrev Bit:=Sigma (fun i:I=>Fin (w i))
abbrev Cube:=Finset (Bit w)
def native (i:I) (x:Cube w):Word (w i):=
  ((WordSimulation.bitWord (fun a=>decide ((⟨i,a⟩:Bit w)∈x))).toNat:ℕ)
theorem native_digit (i:I) (x:Cube w) (k:Fin (w i)):
    (native w i x).val.testBit k=decide ((⟨i,k⟩:Bit w)∈x):=by
  unfold native
  rw [ZMod.val_natCast_of_lt (BitVec.isLt _)]
  exact WordSimulation.bitWord_digit _ _

noncomputable def box [Fintype I]:Cube w≃((i:I)→Word (w i)) where
  toFun x i:=native w i x
  invFun y:=univ.filter (fun b=>(y b.1).val.testBit b.2)
  left_inv x:=by ext ⟨i,k⟩;simp [native_digit]
  right_inv y:=by
    funext i
    apply ZMod.val_injective
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht:t<w i
    · simpa using native_digit w i (univ.filter (fun b:Bit w=>(y b.1).val.testBit b.2)) ⟨t,ht⟩
    · have bound:=Nat.pow_le_pow_right (by decide:0<2) (Nat.le_of_not_gt ht)
      have L:=Nat.testBit_lt_two_pow ((ZMod.val_lt (native w i (univ.filter (fun b:Bit w=>(y b.1).val.testBit b.2)))).trans_le bound)
      have R:=Nat.testBit_lt_two_pow ((ZMod.val_lt (y i)).trans_le bound)
      exact L.trans R.symm

def cell {p:ℕ} (D:Set (Cube w)) (f:Cube w→Word p) (t:ℕ) (b:Bool):Set (Cube w):=
  {x | x∈D ∧ (f x).val.testBit t=b}

inductive Build (c:ℕ):Set (Cube w)→List ℕ→(p:ℕ)→(Cube w→Word p)→Prop
  | atom D L (i:I) (pos:0<w i):Build c D L (w i) (native w i)
  | const (D L) (p:ℕ) (pos:0<p) (z:Word p):Build c D L p (fun _=>z)
  | add {D L p f g}:Build c D L p f→Build c D L p g→Build c D L p (fun x=>f x+g x)
  | sub {D L p f g}:Build c D L p f→Build c D L p g→Build c D L p (fun x=>f x-g x)
  | mul {D L p f g}:Build c D L p f→Build c D L p g→Build c D L p (fun x=>f x*g x)
  | inv {D L p f g}:Build c D L p f→(∀x∈D,f x*g x=1)→Build c D L p g
  | resize {D L p f} (q:ℕ) (pos:0<q):Build c D L p f→Build c D L q (fun x=>((f x).val:Word q))
  | keep {D L p f} (a:ℕ):Build c D L p f→Build c D (a::L) p f
  | shift {D L p a k} {f:Cube w→Word (k+p)} (hk:k≤a) (pos:0<p):Build c D L (k+p) f→(∀x∈D,2^k∣(f x).val)→
      Build c D (a::L) p (fun x=>publicShift p k (f x))
  | agree {D L p f g}:Build c D L p f→(∀x∈D,f x=g x)→Build c D L p g
  | branch {D L p q test f} (t:ℕ) (real:t<q) (low:t<c):Build c D L q test→
      Build c (cell w D test t false) L p f→Build c (cell w D test t true) L p f→Build c D L p f

theorem input_good (i:I) (A c:ℕ):Good (fun b:Bit w=>b.2.val) A c (native w i):=by
  intro t
  by_cases h:t<w i
  · let b:Bit w:=⟨i,⟨t,h⟩⟩
    have bound:mass (weights (fun l:Bit w=>l.2.val) A c) {b}≤2^t:=by
      simp only [mass,Finset.sum_singleton,weights,weight]
      split
      · exact Nat.pow_le_pow_right (by decide) (Nat.sub_le t A)
      · exact Nat.zero_le _
    convert Span.term {b} bound using 1
    funext x
    simpa only [flag,Finset.singleton_subset_iff] using native_digit w i x ⟨t,h⟩
  · convert (Span.zero (v:=weights (fun l:Bit w=>l.2.val) A c) (d:=2^t)) using 1
    funext x
    exact Nat.testBit_lt_two_pow ((ZMod.val_lt (native w i x)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))

#print axioms box
#print axioms input_good
end Paper7.AtomicProgram

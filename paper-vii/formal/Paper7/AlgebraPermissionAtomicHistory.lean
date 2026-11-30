import Paper7.AlgebraPermissionAtomicProgram

/-! Conditional-unit and conditional-quotient legality is sufficient.
A permitted test has a degree-zero Boolean expansion at its current phase.
A whole branch history therefore preserves each output-bit grade. -/
namespace Paper7.AtomicHistory
open Finset AtomicSpan AtomicBits AtomicArithmetic AtomicProgram FinitePrecision
variable {I:Type} [DecidableEq I] {w:I→ℕ} {c:ℕ}
abbrev idx (b:Bit w):ℕ:=b.2.val
def On (c:ℕ) (D:Set (Cube w)) (L:List ℕ) {p:ℕ} (f:Cube w→Word p):Prop:=
  ∃g:Cube w→Word p,Good idx L.sum c g ∧ ∀x∈D,g x=f x

theorem history {D L p f} (h:Build w c D L p f):On c D L f:=by
  induction h with
  | atom D L i _=>exact ⟨_,input_good w i L.sum c,fun _ _=>rfl⟩
  | const D L p _ z=>exact ⟨_,literal z.val,fun _ _=>rfl⟩
  | @add D L p f g _ _ ih ig=>
    obtain ⟨F,eF,hF⟩:=ih;obtain ⟨G,eG,hG⟩:=ig
    exact ⟨_,AtomicArithmetic.add _ _ _ eF eG,fun x hx=>congrArg₂ (·+·) (hF x hx) (hG x hx)⟩
  | @sub D L p f g _ _ ih ig=>
    obtain ⟨F,eF,hF⟩:=ih;obtain ⟨G,eG,hG⟩:=ig
    exact ⟨_,AtomicArithmetic.sub _ _ _ eF eG,fun x hx=>congrArg₂ (·-·) (hF x hx) (hG x hx)⟩
  | @mul D L p f g _ _ ih ig=>
    obtain ⟨F,eF,hF⟩:=ih;obtain ⟨G,eG,hG⟩:=ig
    exact ⟨_,AtomicArithmetic.mul _ _ _ eF eG,fun x hx=>congrArg₂ (·*·) (hF x hx) (hG x hx)⟩
  | @inv D L p f g _ legal ih=>
    obtain ⟨F,eF,hF⟩:=ih
    exact ⟨_,power _ _ _ eF (Fintype.card (Word p)ˣ-1),fun x hx=>by rw [hF x hx];exact unit_reciprocal_power _ _ (legal x hx)⟩
  | @resize D L p f q _ _ ih=>
    obtain ⟨F,eF,hF⟩:=ih
    exact ⟨_,AtomicArithmetic.resize _ _ _ eF q,fun x hx=>by simp only [hF x hx]⟩
  | @keep D L p f a _ ih=>
    obtain ⟨F,eF,hF⟩:=ih
    refine ⟨F,?_,hF⟩
    simpa only [List.sum_cons,pow_zero,Nat.div_one] using transition _ _ _ eF a 0 (Nat.zero_le _)
  | @shift D L p a k f hk _ _ _ ih=>
    obtain ⟨F,eF,hF⟩:=ih
    refine ⟨fun x=>publicShift p k (F x),?_,fun x hx=>by simp only [hF x hx]⟩
    simpa only [Good,publicShift,ZMod.val_natCast,List.sum_cons] using clip (transition _ _ _ eF a k hk) p
  | agree _ eq ih=>
    obtain ⟨F,eF,hF⟩:=ih
    exact ⟨F,eF,fun x hx=>(hF x hx).trans (eq x hx)⟩
  | @branch D L p q test f t _ low _ _ _ it iF iT=>
    obtain ⟨T,eT,hT⟩:=it
    obtain ⟨F,eF,hF⟩:=iF
    obtain ⟨G,eG,hG⟩:=iT
    let flag_ (x:Cube w):=(T x).val.testBit t
    have cheap:Span (weights idx L.sum c) 0 flag_:=small _ _ (low.trans_le (le_max_right _ _)) (eT t)
    refine ⟨fun x=>if flag_ x then G x else F x,?_,?_⟩
    · intro i;convert switch cheap eG eF i using 1;funext x
      dsimp only;cases flag_ x <;> rfl
    · intro x hx
      have actual:flag_ x=(test x).val.testBit t:=by dsimp [flag_];rw [hT x hx]
      cases val:flag_ x
      · simpa [val] using hF x ⟨hx,actual.symm.trans val⟩
      · simpa [val] using hG x ⟨hx,actual.symm.trans val⟩

theorem full {L p f} (h:Build w c Set.univ L p f):Good idx L.sum c f:=by
  obtain ⟨F,good,agree⟩:=history h
  exact (funext (fun x=>agree x (Set.mem_univ _))) ▸ good

#print axioms history
#print axioms full
end Paper7.AtomicHistory

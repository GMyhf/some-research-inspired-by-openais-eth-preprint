import Paper7.DNNFOriginalPublicBankStep

/-! One sweep carries a word through all slots of the original sparse
bank. Each slot is overwritten in place and earlier slots remain stable. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.Interpreter

def location (slot a i : ℕ):=slot+i*(a+1)
def bank (m : ℤ→Bool) (slot carry : ℕ) (a w : ℕ) : Port a⊕Bank a w→Bool :=
  Sum.elim (word m carry) (fun z=>word m (location slot a z.1.val) z.2)
def sweep (carry t a : ℕ) : ℕ→ℕ→List Row
  | 0,_=>[]
  | w+1,slot=>stepRows slot carry t a++sweep carry t a w (slot+(a+1))

theorem span (b a w : ℕ) (j : Fin w) (p : Port a) :
    b≤spot (location b a j.val) p ∧ spot (location b a j.val) p<location b a w := by
  have hi:=Nat.mul_le_mul_right (a+1) (show j.val+1≤w from j.isLt)
  rw [Nat.succ_mul] at hi
  have bit:=fit p
  unfold spot location
  omega

theorem next_slot (slot a i : ℕ) : location (slot+(a+1)) a i=location slot a (i+1):=by
  unfold location;rw [Nat.succ_mul];omega

theorem sweep_low (m : ℤ→Bool) (slot carry t a w : ℕ)
    (bound : location slot a w≤carry) (end_ : carry+a+1≤t) (i : ℕ) (low : i<slot) :
    rows 0 m (sweep carry t a w slot) i=m i := by
  induction w generalizing m slot with
  | zero=>rfl
  | succ w ih=>
    have tail : location (slot+(a+1)) a w≤carry:=by rw [next_slot];exact bound
    have beyond : slot+(a+1)≤carry:=(Nat.le_add_right (slot+(a+1)) _).trans tail
    rw [sweep,Flat.rows_append]
    exact (ih _ _ tail (by omega)).trans (untouched m slot carry t a i (by omega) (Or.inl low) (Or.inl (by omega)))

def pair (v : Port a⊕Bank a (w+1)→Bool) : PairPort a→Bool:=v ∘ Sum.elim Sum.inl (fun p=>.inr (0,p))
def nextInputs (v : Port a⊕Bank a (w+1)→Bool) : Port a⊕Bank a w→Bool:=
  Sum.elim (fun p=>(splitBlock a).run (pair v) (.inr p)) (fun z=>v (.inr (z.1.succ,z.2)))

theorem put_zero (v : Port a⊕Bank a (w+1)→Bool) (p : Port a) :
    (putBlock a (w+1)).run v (0,p)=(splitBlock a).run (pair v) (.inl p):=rfl

theorem put_succ (v : Port a⊕Bank a (w+1)→Bool) (p : Port a) (j : Fin w) :
    (putBlock a (w+1)).run v (j.succ,p)=(putBlock a w).run (nextInputs v) (j,p):=by
  change (putBlock a w).run _ _=_
  congr 1
  funext z;cases z <;> rfl

theorem sweep_value (m : ℤ→Bool) (slot carry t a w : ℕ) (bound : location slot a w≤carry) (end_ : carry+a+1≤t) :
    ∀i : Fin w,∀p : Port a,rows 0 m (sweep carry t a w slot) (spot (location slot a i.val) p)=
      (putBlock a w).run (bank m slot carry a w) (i,p) := by
  induction w generalizing m slot with
  | zero=>intro i;exact i.elim0
  | succ w ih=>
    let M:=rows 0 m (stepRows slot carry t a)
    let slot':=slot+(a+1)
    let env:=bank m slot carry a (w+1)
    have tail : location slot' a w≤carry:=by dsimp [slot'];rw [next_slot];exact bound
    have start : slot'≤carry:=(Nat.le_add_right _ _).trans tail
    have get:=installed m slot carry t a (by dsimp [slot'] at start;omega) end_
    have env0 : pair env=Sum.elim (word m carry) (word m slot):=by
      funext p;cases p <;> simp [pair,env,bank,location]
    have ctx : bank M slot' carry a w=nextInputs env:=by
      funext arg
      cases arg with
      | inl p=>
        change M (spot carry p)=(splitBlock a).run (pair env) (.inr p)
        rw [env0];exact get (.inr p)
      | inr q=>
        obtain ⟨j,p⟩:=q
        have somewhere:=span slot' a w j p
        have less : spot (location slot' a j.val) p<carry:=somewhere.2.trans_le tail
        have stable:=untouched m slot carry t a (spot (location slot' a j.val) p) (by omega) (Or.inr ((Nat.add_assoc slot a 1).le.trans somewhere.1)) (Or.inl less)
        change M (spot (location slot' a j.val) p)=m (spot (location slot a j.succ.val) p)
        exact stable.trans (congrArg (fun h=>m (spot h p)) (next_slot slot a j.val))
    intro i p
    rw [sweep,Flat.rows_append]
    refine Fin.cases ?_ (fun j=>?_) i
    · have low : spot slot p<slot':=by dsimp [spot,slot'];have h:=fit p;omega
      have clean:=sweep_low M slot' carry t a w tail end_ (spot slot p) low
      have h:=get (.inl p)
      rw [←env0] at h
      change rows 0 M (sweep carry t a w slot') (spot (location slot a 0) p)=_
      rw [show location slot a 0=slot by simp [location],clean,put_zero]
      exact h
    · have recurse:=ih M slot' tail j p
      rw [ctx] at recurse
      have addr : location slot a j.succ.val=location slot' a j.val:=(next_slot slot a j.val).symm
      rw [addr,put_succ]
      exact recurse

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.sweep_value

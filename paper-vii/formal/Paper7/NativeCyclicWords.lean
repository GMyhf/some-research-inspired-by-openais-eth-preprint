import Paper7.NativeCyclicPowerProgram
import Paper7.NativeFixedBlocks
import Paper7.NativeBinaryEqualityTemplate

namespace Paper7.NativeCyclicMachine
open NativeAKS NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

theorem word_injective (w x y:ℕ) (xb:x<2^w) (yb:y<2^w)
    (same:BitStream.low w x []=BitStream.low w y []):x=y:=by
  have h:=congrArg (fun bs:List Bool=>NativeJetBinaryPower.exponent bs.reverse) same
  dsimp only at h
  rw [NativeJetBinaryPower.padded_exact _ _ xb,NativeJetBinaryPower.padded_exact _ _ yb] at h
  exact h

theorem represented_window (w r:ℕ) {n:ℕ} (m:ℤ→Bool) (a:ℕ) (x:Cyclic n r) (raw:Rep w r m a x):
    view m a (w*r)=NativeMoment.blocks r (fun i=>BitStream.low w (x (i:ZMod r)).val []):=by
  rw [Nat.mul_comm w r]
  exact NativeFixedBlocks.collected w r a _ m raw

theorem represented_injective (w r:ℕ) {n:ℕ} [NeZero n] [NeZero r] (m:ℤ→Bool) (a b:ℕ)
    (x y:Cyclic n r) (small:n<2^w) (ax:Rep w r m a x) (by_:Rep w r m b y):
    view m a (w*r)=view m b (w*r) ↔ x=y:=by
  constructor
  · intro same
    apply Finsupp.ext
    intro z
    have fit:w*z.val+w≤w*r:=by
      have h:=Nat.mul_le_mul_left w z.val_lt
      rw [Nat.mul_succ] at h
      exact h
    have words:=subview m m a b (w*r) same (w*z.val) w fit
    rw [ax z.val z.val_lt,by_ z.val z.val_lt,ZMod.natCast_zmod_val] at words
    exact ZMod.val_injective n (word_injective w _ _ ((ZMod.val_lt _).trans small) ((ZMod.val_lt _).trans small) words)
  · rintro rfl
    rw [represented_window w r m a x ax,represented_window w r m b x by_]

theorem compared (w r a b dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (n:ℕ) [NeZero n] [NeZero (r.eval v)] (x y:Cyclic n (r.eval v))
    (small:n<2^w.eval v) (af:a.eval v+w.eval v*r.eval v≤dst.eval v)
    (bf:b.eval v+w.eval v*r.eval v≤dst.eval v)
    (ax:Rep (w.eval v) (r.eval v) m (a.eval v) x) (by_:Rep (w.eval v) (r.eval v) m (b.eval v) y):
    let out:=rows 0 m ((equalTemplate (w.times r) a b dst).rows v)
    out (dst.eval v)=(by classical exact decide (x=y):Bool) ∧ ∀i:ℕ,i<dst.eval v → out i=m i:=by
  classical
  rw [equal_printed,Term.times_value]
  exact ⟨(equal_value _ _ _ _ m af bf).trans (Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using (represented_injective _ _ m _ _ x y small ax by_))),
    equal_old _ _ _ _ m af bf⟩

theorem copied (w r a dst:ℕ) {n:ℕ} (m:ℤ→Bool) (x:Cyclic n r)
    (disjoint:a+w*r≤dst ∨ dst+w*r≤a) (raw:Rep w r m a x):
    Rep w r (rows 0 m (copyRows (w*r) a dst)) dst x:=by
  have all_:=copy_value (w*r) a dst m disjoint
  intro i hi
  have fit:w*i+w≤w*r:=by
    have h:=Nat.mul_le_mul_left w hi
    rw [Nat.mul_succ] at h
    exact h
  exact (subview _ m dst a (w*r) all_ (w*i) w fit).trans (raw i hi)

end Paper7.NativeCyclicMachine
#print axioms Paper7.NativeCyclicMachine.compared

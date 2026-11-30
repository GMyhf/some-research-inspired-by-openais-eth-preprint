import Paper7.NativeFieldChoice
import Paper7.NativePublicBinaryField

/-! A short, untrusted-width source field is zero extended to the
physical search width. All candidates up to the measured input length
then have distinct words, even on a source with a very short header. -/
namespace Paper7.NativePaddedParameter
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter BooleanTree
open CircuitLanguages.Preparation ResidueSlices

def count (s:Term k):=s.plus (.constant 1)
def fresh (F:Family (k+1)) (s a b keep:Term k):=
  (NativeFieldChoice.addressLimit F (count s) keep).plus (a.plus b)
def sample (s a b:Term k):Formula (k+1):=
  takeBit a.up b.up (s.up.minus (index k))
def code (F:Family (k+1)) (s a b keep:Term k):Family k:=
  let d:=fresh F s a b keep
  .seq (paint (count s) d (sample s a b)) (NativeFieldChoice.code F s (count s) d keep)

theorem padded (s a b d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (room:a.eval v+b.eval v≤d.eval v):
    let out:=rows 0 m ((paint (count s) d (sample s a b)).rows v)
    view out (d.eval v) (s.eval v+1)=(BitStream.low (s.eval v+1) (number m (a.eval v) (b.eval v)) []).reverse ∧
      ∀j:ℕ,j<d.eval v → out j=m j:=by
  obtain ⟨hw,old⟩:=painted (count s) d (sample s a b) v m (by
    intro i _;apply digit_safe;simpa only [Term.lifted] using room)
  refine ⟨?_,old⟩
  rw [view_ofFn,low_digits,NativePublicBinary.reverse_ofFn];apply congrArg List.ofFn;funext i
  have tmp:=digit a.up b.up (s.up.minus (index k)) (extend v i.val) m
  have h: (sample s a b).value (extend v i.val) m=(number m (a.eval v) (b.eval v)).testBit (s.eval v-i.val):=by
    simpa only [sample,Term.lifted,Term.minus,Term.eval,Bin.eval,index,extend,Fin.lastCases_last] using tmp
  simpa only [Fin.rev,Fin.val_mk,Nat.add_sub_add_right] using (hw i).trans h

theorem selected (F:Family (k+1)) (s a b keep:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (x:ℕ)
    (small:x≤s.eval v) (field:number m (a.eval v) (b.eval v)=x):
    let K:=(NativeFieldChoice.addressLimit F (count s) keep).eval v
    ∀j:ℕ,j<K → rows 0 m ((code F s a b keep).rows v) j=rows 0 m (F.rows (extend v x)) j:=by
  let K:=(NativeFieldChoice.addressLimit F (count s) keep).eval v
  let d:=fresh F s a b keep
  let next_:=rows 0 m ((paint (count s) d (sample s a b)).rows v)
  have ad:d.eval v=K+(a.eval v+b.eval v):=rfl
  obtain ⟨input,old⟩:=padded s a b d v m (by omega)
  rw [field] at input
  have inside:=NativeFieldChoice.bounded F (count s) keep v x (by change x<s.eval v+1;omega)
  have choice:=NativeFieldChoice.value F s (count s) d keep v x next_ Nat.lt_two_pow_self.le (by exact Nat.lt_succ_of_le small) input
  dsimp only
  intro j hj
  simp only [code,Family.rows,rows_append]
  exact (choice j hj).trans (NativeFamilyMemory.congr_below K _ next_ m inside (fun i hi=>old i (by omega)) j hj)

end Paper7.NativePaddedParameter
#print axioms Paper7.NativePaddedParameter.selected

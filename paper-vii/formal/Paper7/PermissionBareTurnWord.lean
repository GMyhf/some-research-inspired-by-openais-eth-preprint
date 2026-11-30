import Paper7.PermissionBareWordDigit
import Paper7.DNNFExplicitNativePublicParity
import Paper7.FinitePrecisionSlotSegments

/-! Public radix-64 coordinates are transformed a digit at a time by
the printed slot word. This is the actual physical packet-label
involution: every one of the six bits of every symbol is retained. -/
namespace Paper7.PermissionBareTurnWord
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open WordSimulation.Bitonic WordSimulation.Bitonic.PublicTrace
open DNNF.Explicit.NativeMarker PermissionBarePublicFormula PermissionBareWordDigit SourceSeats

def choose_ (key yes_ no_:Test d):Test d:=
  .both (.neg (.both key (.neg yes_))) (.neg (.both (.neg key) (.neg no_)))
theorem choices (key yes_ no_:Test d) (v:Fin d→ℕ):
    (choose_ key yes_ no_).holds v↔((key.holds v→yes_.holds v)∧(¬key.holds v→no_.holds v)):=by
  simp only [choose_,Test.holds];tauto

def first (T x u v out:Term d):Test d:=
  everyMask T (choose_ (maskTest index x.up) (same (sixth index) out.up v.up) (same (sixth index) out.up u.up))

theorem switched (T x u v out:Term d) (env:Fin d→ℕ) (size:T.eval env=2^a):
    (first T x u v out).holds env ↔
      ∀j<a,(out.eval env)/64^j%64=(if (x.eval env).testBit j then v.eval env else u.eval env)/64^j%64:=by
  rw [first,every _ _ _ size]
  apply forall_congr';intro j;apply forall_congr';intro _
  let s:=extend env (2^j)
  have ij:index.eval s=2^j:=index_value ..;have exp:=scale index s ij
  have pos:0<(sixth index).eval s:=exp ▸ Nat.pow_pos (by decide)
  rw [choices,mask_correct _ _ _ (by rw [index_value,slots_pow]),equal_ _ _ _ _ pos,equal_ _ _ _ _ pos]
  change (_ ∧ _)↔_
  simp only [exp,s,Term.lifted]
  cases (x.eval env).testBit j <;>simp

theorem actual (T x u v out:Term d) (env:Fin d→ℕ) (s:Slot a) (c:Cell a 64) (w:Word a 64)
    (size:T.eval env=2^a) (sx:x.eval env=s.val) (cu:u.eval env=(finFunctionFinEquiv c.1).val)
    (cv:v.eval env=(finFunctionFinEquiv c.2).val) (out_:out.eval env=(finFunctionFinEquiv w).val):
    (first T x u v out).holds env ↔ w=(turn s c).1:=by
  rw [switched _ _ _ _ _ _ size,sx,cu,cv,out_]
  constructor
  · intro same_;funext i;apply Fin.ext
    have z:=same_ i.val i.isLt
    rw [read_word w i] at z
    change _=(if ModeLabels.digit i.val s.val then c.2 i else c.1 i).val
    rw [ExposureSeats.digit_bit];cases h:s.val.testBit i.val <;>simp only [h,Bool.false_eq_true,if_false,if_true] at z ⊢
    · exact z.trans (read_word c.1 i)
    · exact z.trans (read_word c.2 i)
  · rintro rfl j hj
    let i:Fin a:=⟨j,hj⟩
    rw [show (finFunctionFinEquiv (turn s c).1).val/64^j%64=((turn s c).1 i).val from read_word _ i]
    change (if ModeLabels.digit j s.val then c.2 i else c.1 i).val=_
    rw [ExposureSeats.digit_bit];cases s.val.testBit j <;>simp only [Bool.false_eq_true,if_false,if_true]
    · exact (read_word c.1 i).symm
    · exact (read_word c.2 i).symm

end Paper7.PermissionBareTurnWord
#print axioms Paper7.PermissionBareTurnWord.actual

import Paper7.CircuitLanguageResidueDigits
import Paper7.NativeBinaryPaddedCodec

/-! A public numerical parameter is converted to actual binary source
bits by a physical Pascal computation, then copied in MSB-first order.
No binary digits are supplied as instruction-generation advice. -/
namespace Paper7.NativePublicBinary
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation

def flip (s : Term k):Term (k+1):=s.up.minus (ResidueSlices.index k)
def formula (s n b : Term k):Formula (k+1):=
  ResidueDigits.label n.up (ResidueDigits.place s n b).up (flip s)
def code (s n b : Term k):Family k:=
  .seq (ResidueDigits.code s n b)
    (ResidueSlices.paint (s.plus (.constant 1)) (ResidueDigits.limit s n b) (formula s n b))

theorem reverse_ofFn (f : Fin n→α):
    (List.ofFn f).reverse=List.ofFn (fun i=>f i.rev):=by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_reverse,List.getElem_ofFn,List.length_ofFn]
  congr 1
  apply Fin.ext
  simp only [Fin.rev,Fin.val_mk]
  omega

theorem generated (s n b : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    let out:=rows 0 m ((code s n b).rows v)
    view out ((ResidueDigits.limit s n b).eval v) (s.eval v+1)=
      (BitStream.low (s.eval v+1) (n.eval v) []).reverse ∧
      ∀j:ℕ,j≤b.eval v → out j=m j:=by
  let p:=rows 0 m ((ResidueDigits.code s n b).rows v)
  let a:=(ResidueDigits.limit s n b).eval v
  have space:=ResidueDigits.space s n b v
  have initial:=ResidueDigits.actual s n b v m
  have safe (j : ℕ) (hj:j<(s.plus (.constant 1)).eval v):(formula s n b).safe (extend v j) a:=by
    apply ResidueDigits.label_safe
    simp only [flip,Term.lifted,Term.minus,Term.eval,Bin.eval,ResidueSlices.index,extend,Fin.lastCases_last]
    dsimp only [a]
    omega
  obtain ⟨bits,old⟩:=ResidueSlices.painted (s.plus (.constant 1)) (ResidueDigits.limit s n b) (formula s n b) v p safe
  have digits (i : Fin (s.eval v+1)):
      (formula s n b).value (extend v i.val) p=(n.eval v).testBit (s.eval v-i.val):=by
    have label:=ResidueDigits.label_bit n.up (ResidueDigits.place s n b).up (flip s) (extend v i.val) p
      (by
        intro nonzero
        have bit:=initial.1 ⟨s.eval v-i.val,by omega⟩ (by simpa only [Term.lifted] using nonzero)
        simpa only [flip,Term.lifted,Term.minus,Term.eval,Bin.eval,ResidueSlices.index,extend,Fin.lastCases_last] using bit)
    simpa only [formula,flip,Term.lifted,Term.minus,Term.eval,Bin.eval,ResidueSlices.index,extend,Fin.lastCases_last] using label
  dsimp only;simp only [code,Family.rows,rows_append]
  constructor
  · rw [view_ofFn,low_digits,reverse_ofFn]
    apply congrArg List.ofFn
    funext i
    have hit:=bits i
    have value:=hit.trans (digits i)
    simpa only [Fin.rev,Fin.val_mk,Nat.add_sub_add_right] using value
  · intro j hj
    exact (old j (by omega)).trans (initial.2 j hj)

#print axioms generated
end Paper7.NativePublicBinary

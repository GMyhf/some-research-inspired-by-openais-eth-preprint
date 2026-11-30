import Paper7.NativeArithmeticFile
import Paper7.WordMultiTapeEmitterTermControl
import Paper7.WordMultiTapeTableauEnumeration

/-! A fixed counter printer writes one rectangular arithmetic record.
The register count, precision and two absolute source locations are
runtime parameters. Each emitted symbol is an actual Boolean bit. -/
namespace Paper7.NativeArithmeticFile.Transpose
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter

def compareBit (p q : Term d) : Printer Bool d:=ifEq p q (letter true) (letter false)
def hot (count key : Term d) : Printer Bool d:=forBound count (compareBit (.var (Fin.last d)) key.up)
def literalDigit (b : Bool) (i : Term d) : Printer Bool d:=
  if b then compareBit i (.constant 0) else letter false
def valueField (width : Term d) (b : Bool) : Printer Bool d:=forBound width (literalDigit b (.var (Fin.last d)))
def record (Q width a b : Term d) (kind : Fin 4) (lit : Bool) : Printer Bool d:=
  append (hot (.constant 4) (.constant kind.val)) (append (hot Q a) (append (hot Q b) (valueField width lit)))

theorem compare_bit (p q : Term d) (v : Fin d→ℕ) : (compareBit p q).text v=[decide (p.eval v=q.eval v)]:=by
  rw [compareBit,eq_test];split <;> simp_all [letter]

theorem range_text (n : ℕ) (f : ℕ→Bool) : (List.range n).map f=List.ofFn (fun i : Fin n=>f i.val):=by
  apply List.ext_getElem <;> simp

theorem hot_value (n j : Term d) (v : Fin d→ℕ) :
    (hot n j).text v=List.ofFn (fun i : Fin (n.eval v)=>decide (i.val=j.eval v)):=by
  simp only [hot,repeated,compare_bit,Term.eval,extend,Fin.lastCases_last,Term.lifted,UniformTableau.single_map,range_text]

theorem digit_text (b : Bool) (i : Term d) (v : Fin d→ℕ) :
    (literalDigit b i).text v=[(if b then 1 else 0 : ℕ).testBit (i.eval v)]:=by
  cases b with
  | false=>simp [literalDigit,letter]
  | true=>
    simp only [literalDigit,if_true,compare_bit,Term.eval,List.singleton_inj]
    apply Bool.eq_iff_iff.mpr;simp [Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem constant_field (width : Term d) (b : Bool) (v : Fin d→ℕ) :
    (valueField width b).text v=NativeBinary.encode (width.eval v) ((if b then 1 else 0 : ℕ):FinitePrecision.Word (width.eval v)):=by
  simp only [valueField,repeated,digit_text,Term.eval,extend,Fin.lastCases_last,UniformTableau.single_map,range_text,
    NativeBinary.encode_cast,NativeBinary.low_digits]

theorem record_value (Q width x y : Term d) (k : Fin 4) (b : Bool) (v : Fin d→ℕ) :
    (record Q width x y k b).text v=(Instruction.mk (w:=width.eval v) k (x.eval v) (y.eval v)
      ((if b then 1 else 0 : ℕ):FinitePrecision.Word (width.eval v))).bits (Q.eval v):=by
  simp only [record,append,hot_value,constant_field,Term.eval,Instruction.bits,List.append_assoc]

end Paper7.NativeArithmeticFile.Transpose
#print axioms Paper7.NativeArithmeticFile.Transpose.record_value

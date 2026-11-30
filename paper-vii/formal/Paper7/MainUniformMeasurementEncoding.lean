import Paper7.MainUniformMeasurementVector

/-! The compact concatenation of the shifted coordinates distinguishes every
legal measurement word, including the empty word. -/
noncomputable section
namespace Paper7.MainUniform.MeasurementVector
open NativeDfsControl NativeDfsControl.Files Numbers NativeBinary

def encodeVector (D n:ℕ) (y:Fin n→MainMeasurements.Bounded D):Word:=
  Words.bank (width D) n (Words.expansion (fun j=>(digit D (y j)).val))

theorem slice (D n:ℕ) (y:Fin n→MainMeasurements.Bounded D) (i:Fin n):
    ((encodeVector D n y).drop (i.val*width D)).take (width D)=encode (width D) ((digit D (y i)).val:FinitePrecision.Word (width D)):=by
  let f:=Words.expansion (fun j:Fin n=>((digit D (y j)).val:ℤ))
  let w:=width D
  change ((Words.bank w n f).drop (i.val*w)).take w=_
  rw [Words.parts w n i.val f i.isLt,List.drop_left' (Words.size w i.val f),List.take_left' (encode_length _)]
  simp only [f,Words.expanded,Int.cast_natCast,w]

theorem bitword_injective {w:ℕ} (i j:Fin (2^w)) (eq_:encode w (i.val:FinitePrecision.Word w)=encode w (j.val:FinitePrecision.Word w)):i=j:=by
  simp only [encode_cast,low_digits,List.ofFn_inj] at eq_
  apply Fin.ext;apply Nat.eq_of_testBit_eq;intro k;by_cases small:k<w
  · exact congrFun eq_ ⟨k,small⟩
  · have bound:=Nat.pow_le_pow_right (by decide:0<2) (Nat.le_of_not_gt small)
    rw [Nat.testBit_lt_two_pow (i.isLt.trans_le bound),Nat.testBit_lt_two_pow (j.isLt.trans_le bound)]

theorem injective (D n:ℕ):Function.Injective (encodeVector D n):=by
  intro x y same;funext i;apply (alphabet D).injective;apply Fin.ext
  have at_:=congrArg (fun f:Word=>(f.drop (i.val*width D)).take (width D)) same
  change ((encodeVector D n x).drop (i.val*width D)).take (width D)=((encodeVector D n y).drop (i.val*width D)).take (width D) at at_
  rw [slice,slice] at at_
  exact congrArg (fun a:Fin (2^width D)=>a.val) (bitword_injective ⟨_,(digit D (x i)).isLt.trans_le (big D)⟩ ⟨_,(digit D (y i)).isLt.trans_le (big D)⟩ at_)

theorem equal_ {α:Type} {s a b:α→Word} (left:Computes s a) (right:Computes s b):Computes s (fun x=>[decide (a x=b x)]):=
  (left.both right).then_ (NativeValueOracle.WordCompare.equal.reindex (fun x=>(a x,b x))).computes
end Paper7.MainUniform.MeasurementVector
#print axioms Paper7.MainUniform.MeasurementVector.injective

import Paper7.CircuitLanguageExplicitDecodeGate
import Paper7.CircuitLanguageResidueSpelling

/-! The dynamic field scanner returns exactly the same gate as the
original C1 decoder on each physical record, including invalid tags
and noncanonical encodings of unused operands. -/
namespace Paper7.CircuitLanguages.Preparation.ExplicitFile
open CircuitEncoding CircuitEncoding.Code NativeBinary ExplicitGate

theorem read_number (raw : ℤ→Bool) (a B : ℕ) (tail : List Bool):
    Code.readNumber B (view raw a B++tail)=some (ExplicitAddress.numeric raw a B,tail):=by
  rw [ResidueSpelling.slice,Code.readNumber,Code.readBits_ofFn];rfl

theorem chunks (raw : ℤ→Bool) (a B : ℕ):
    let r:=fetch raw a B
    view raw a (6+2*B)=[r.t,r.u,r.a,r.b,r.c,r.d]++(view raw (a+6) B++view raw (a+6+B) B):=by
  rw [show 6+2*B=6+(B+B) by omega,view_append,view_append]
  congr 1

theorem read_one (raw : ℤ→Bool) (w i a B : ℕ) (tail : List Bool):
    Code.readGate w i B (view raw a (6+2*B)++tail)=((fetch raw a B).build w i).map (fun g=>(g,tail)):=by
  let r:=fetch raw a B
  rw [chunks]
  simp only [List.cons_append,List.nil_append,List.append_assoc,Code.readGate,read_number,Option.bind_eq_bind,Option.bind_some]
  change (do let g←r.build w i;return (g,tail))=(r.build w i).map (fun g=>(g,tail))
  cases r.build w i <;>rfl

end Paper7.CircuitLanguages.Preparation.ExplicitFile
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitFile.read_one


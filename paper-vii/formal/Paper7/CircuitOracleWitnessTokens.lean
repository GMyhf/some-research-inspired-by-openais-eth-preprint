import Paper7.CircuitOracleWitnessAddressShape
import Paper7.CircuitOracleWitnessTokenKernel

namespace Paper7.CircuitLanguages.Relativized.WitnessTokens
open WitnessSearch WitnessShape Gates

def firstBits:Word:=[false,true,false,false,false]
def fields (c : Circuit w) (i : Fin w):Word:=CircuitEncoding.Code.field (WitnessShape.wide c) w++CircuitEncoding.Code.field (WitnessShape.wide c) i.val
def record_ (c : Circuit w) (i : Fin w):List Token:=plain firstBits++(.choose::plain (fields c i))
def table (c : Circuit w):=(List.finRange w).flatMap (record_ c)
def script (e : ℕ→ℕ) (c : Circuit w):=plain (preamble c)++(table c++plain (suffix_ e c))

theorem record_width (c : Circuit w) (i : Fin w):width_ (record_ c i)=1:=by simp [record_,width_append,plain_width,width_]
theorem record_size (c : Circuit w) (i : Fin w):footprint (record_ c i)=span c:=by
  simp only [record_,size_append,plain_size,footprint,fields,List.length_append,CircuitEncoding.Code.field_length];change 5+(_+_+2)=_;unfold span;omega
theorem record_value (c : Circuit w) (i : Fin w) (s : Word):render (record_ c i) s=WitnessShape.record_ c i s.head?:=by
  rw [record_,rendered,plain_width,plain_render,List.drop_zero,render,plain_render];rfl

end Paper7.CircuitLanguages.Relativized.WitnessTokens
#print axioms Paper7.CircuitLanguages.Relativized.WitnessTokens.record_value

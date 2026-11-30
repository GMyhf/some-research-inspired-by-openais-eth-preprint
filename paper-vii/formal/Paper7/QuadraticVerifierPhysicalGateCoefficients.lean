import Paper7.QuadraticVerifierPhysicalGateLowWeight

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open SelectedInterpolation

def Source.dimension (s : Source w g):=w+SelectedIndex.count s.cut
def Source.polynomial (s : Source w g) (r : Fin (SelectedIndex.count s.cut+1)):Poly s.dimension:=
  sample (SelectedIndex.equation s.program s.output s.cut r)
theorem field_sub (x y : F):Tape.bit (x-y)=((Tape.bit x) ^^ (Tape.bit y)):=by
  rcases field_zero_or_one x with hx|hx <;>rcases field_zero_or_one y with hy|hy <;>subst x <;>subst y <;>decide
theorem bit_gate (b : Bool):Tape.bit (GateRows.bit b)=b:=by cases b <;>decide
theorem Source.sampled (s : Source w g) (r : Fin (SelectedIndex.count s.cut+1)) (a b : ℕ):
    Tape.bit (SelectedIndex.equation s.program s.output s.cut r (point s.dimension a b))=s.probeBit r.val a b:=
  (congrArg Tape.bit (addressedValue s r a b).symm).trans (bit_gate _)

theorem Source.constSample (s : Source w g) (r : Fin (SelectedIndex.count s.cut+1)):
    Tape.bit (s.polynomial r).c=s.probeBit r.val s.dimension s.dimension:=by
  have h:=s.sampled r s.dimension s.dimension;rw [point_zero] at h
  simpa only [Source.polynomial,sample,poly_c] using h
theorem Source.linSample (s : Source w g) (r : Fin (SelectedIndex.count s.cut+1)) (i : Fin s.dimension):
    Tape.bit ((s.polynomial r).l i)= (s.probeBit r.val i.val s.dimension ^^ s.probeBit r.val s.dimension s.dimension):=by
  have a:=s.sampled r i.val s.dimension;rw [point_single] at a
  have b:=s.sampled r s.dimension s.dimension;rw [point_zero] at b
  simp only [Source.polynomial,sample,poly_l,Vector.getElem_ofFn,field_sub,a,b]
theorem Source.quadSample (s : Source w g) (r : Fin (SelectedIndex.count s.cut+1)) (i j : Fin s.dimension):
    Tape.bit ((s.polynomial r).q i j)=if i.val<j.val then
      ((s.probeBit r.val i.val j.val ^^ s.probeBit r.val i.val s.dimension) ^^ s.probeBit r.val j.val s.dimension) ^^ s.probeBit r.val s.dimension s.dimension else false:=by
  have a:=s.sampled r i.val j.val;rw [point_pair] at a
  have b:=s.sampled r i.val s.dimension;rw [point_single] at b
  have c:=s.sampled r j.val s.dimension;rw [point_single] at c
  have d:=s.sampled r s.dimension s.dimension;rw [point_zero] at d
  by_cases h:i<j
  · simp only [Source.polynomial,sample,poly_q,Vector.getElem_ofFn,h,if_true,Tape.bit_add,field_sub,a,b,c,d,show i.val<j.val from h]
  · simp only [Source.polynomial,sample,poly_q,h,if_false,show ¬i.val<j.val from h];decide

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.Source.quadSample

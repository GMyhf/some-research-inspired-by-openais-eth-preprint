import Paper7.CreationOrderIndicator
import Paper7.SampleCurveProgram
import Paper7.FinitePrecisionProgressionNewton
import Paper7.FinitePrecisionShiftDifference

/-! The canonical 2-to-3 bit creation on precisely 0,1,2,3,4 has fourth
difference −4. An integral polynomial on those points has fourth difference
divisible by 24. -/

namespace Paper7.CreationOrder

open FinitePrecision PromisePrecision MvPolynomial
open TruncatedProbeMenu (Base reduce)

abbrev Five := Fin 5
def fiveRaw (_:Unit) (x:Five) : ℤ := (x.val:ℤ)
def twoBits (x:Five) : Word 2 := (x.val:Word 2)
def threeBits (x:Five) : Word 3 := ((twoBits x).val:Word 3)

theorem five_in : Represents (K (evaluationOrder fiveRaw) 2) 3 threeBits := by
  have hf : Represents (evaluationOrder fiveRaw) 2 twoBits :=
    ⟨fun x=>(fiveRaw () x:Base),Algebra.subset_adjoin (Set.mem_range_self ()),fun x=>map_intCast _ _⟩
  exact ⟨digit twoBits,canonical_mem hf,fun x=>map_natCast _ _⟩

theorem fourth_difference :
    mixedDifference (fun x:UnaryBox 5=>((twoBits (x ())).val:ℤ)) (fun _=>Fin.last 4) = -4 := by
  change mixedDifference (fun x:UnaryBox 5=>(((x ()).val%4:ℕ):ℤ)) (fun _=>Fin.last 4)=_
  rw [unary_difference 5 (fun n:ℕ=>((n%4:ℕ):ℤ)) (fun _=>Fin.last 4)]
  change (fwdDiff (1:ℕ))^[4] (fun x:ℕ=>((x%4:ℕ):ℤ)) 0 = _
  decide

theorem five_out : ¬Represents (evaluationOrder fiveRaw) 3 threeBits := by
  intro hit
  have gate := (arbitrary_promise_iff fiveRaw [] 3 threeBits).mpr hit
  obtain ⟨P,ep⟩:=SampleCurve.original_polynomial gate rfl
  let F (x:UnaryBox 5) : ℤ := (twoBits (x ())).val
  have rep : ProgressionNewton.Represented 0 1 5 3 F := by
    refine ⟨P,fun x=>?_⟩
    have e := congrFun ep (x ())
    change (eval (fun i=>fiveRaw i (x ())) P : ZMod 8)=((twoBits (x ())).val:ZMod 8) at e
    have h := (ZMod.intCast_eq_intCast_iff (eval (fun i=>fiveRaw i (x ())) P) (F x) 8).mp
      (by simpa only [F,Int.cast_natCast] using e)
    simpa only [zero_add,one_mul,fiveRaw] using h
  obtain ⟨b,hb⟩ := (ProgressionNewton.criterion ..).mp rep (fun _=>Fin.last 4)
  rw [show mixedDifference F (fun _=>Fin.last 4) = -4 from fourth_difference] at hb
  change ((1:ℤ)^4*(Nat.factorial 4:ℤ))*b ≡ -4 [ZMOD (2:ℤ)^3] at hb
  norm_num [Nat.factorial,Int.ModEq,Int.mul_emod] at hb

theorem five_low {w:ℕ} (hw:w≤2) (x:Five) : reduce w (digit twoBits x)=(x.val:Word w) := by
  have h : reduce 2 (digit twoBits x)=twoBits x := (map_natCast (reduce 2) (twoBits x).val).trans (ZMod.natCast_zmod_val _)
  have e := congrArg (narrow hw) h
  simpa only [reduce_narrow,twoBits,map_natCast] using e

#print axioms five_in
#print axioms five_out
#print axioms fourth_difference
#print axioms five_low

end Paper7.CreationOrder

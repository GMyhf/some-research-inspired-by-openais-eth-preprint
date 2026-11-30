import Paper7.GlobalParityMomentWords
import Paper7.QuantumBareParameters
import Paper7.NativePublicNumberFiles
import Paper7.NativeDfsNumberedField
import Paper7.NativeDfsFileTerms

/-! All public moment parameters are computed from ordinary unary
fields. The tower degree is selected from the witness length, and
the exponent is written in its exact most-significant-bit-first form. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open NativeDfsControl.Files GlobalParityBinaryTower GlobalParityRawSamples NativePublicNumbers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
theorem as_field (j:ℕ):CircuitEncoding.Code.field j.size j=NativeJetBinaryPower.binary j:=by
  let bs:=NativeJetBinaryPower.binary j
  have len:bs.length=j.size:=NativeJetBinaryPower.binary_length j
  let x:=fun i:Fin j.size=>bs[i.val]'(by rw [len];exact i.isLt)
  have spelled:List.ofFn x=bs:=by
    rw [←List.ofFn_getElem bs];apply List.ext_getElem
    · simp [len]
    · intro i hi hj;simp [x]
  have index_:FiniteThreshold.number x=j:=by
    rw [←spelling,spelled];exact binary_exponent j
  have same:FiniteThreshold.digits j.size j=x:=FiniteThreshold.number_injective _ ((FiniteThreshold.number_digits _ _ (Nat.lt_size_self _)).trans index_.symm)
  rw [CircuitEncoding.Code.field,same];exact spelled

theorem dyadic_from {α:Type} (src:α→Word) (n:α→ℕ) (pos:∀x,0<n x) (measure:Prints src (fun x=>tally (n x))):
    Prints src (fun x=>tally (width (level (n x)))):=by
  have log:=logarithm_from src n pos measure
  have double_:Prints src (fun x=>tally (2*n x)):=(measure.append measure).congr (fun x=>by simp only [tally,two_mul,List.replicate_add])
  have bound (x):2^(level (n x))≤2*n x:=(dimension _ ▸ (widths (n x) (pos x)).2.le)
  exact (power_from src (fun x=>level (n x)) (fun x=>2*n x) bound log double_).congr (fun x=>by rw [dimension])

theorem binary_from {α:Type} (src:α→Word) (j:α→ℕ) (measure:Prints src (fun x=>tally (j x))):
    Prints src (fun x=>NativeJetBinaryPower.binary (j x)):=by
  have succ_:Prints src (fun x=>tally (j x+1)):= (measure.append (constant src [true])).congr
    (fun x=>by simp [tally,List.replicate_add])
  have size_:Prints src (fun x=>tally (j x).size):=(logarithm_from src (fun x=>j x+1) (fun _=>Nat.zero_lt_succ _) succ_).congr (fun x=>by rw [QuantumBare.bitwidth])
  exact (binaryId src (fun x=>(j x).size) j size_ measure (fun x=>Nat.lt_size_self _)).congr (fun x=>as_field _)

theorem mask_layout (a:Fin m):List.ofFn (fun i:Fin m=>decide (a=i))=
    List.replicate a.val false++(true::List.replicate (m-(a.val+1)) false):=by
  apply List.ext_getElem
  · simp;omega
  · intro j hj ht;rw [List.getElem_ofFn]
    by_cases before:j<a.val
    · rw [List.getElem_append_left (by simpa using before),List.getElem_replicate]
      exact decide_eq_false (fun eq=>by have:=congrArg Fin.val eq;change a.val=j at this;omega)
    · rw [List.getElem_append_right (by simp;omega)];simp only [List.length_replicate]
      by_cases at_:j=a.val
      · subst j;simp
      · have left:j-a.val=(j-(a.val+1))+1:=by omega
        simp only [left,List.getElem_cons_succ,List.getElem_replicate]
        exact decide_eq_false (fun eq=>at_ (congrArg Fin.val eq).symm)
#print axioms dyadic_from
#print axioms binary_from
#print axioms mask_layout
end Paper7.GlobalParityMoment
end

import Paper7.NativeValueRelativeSuffix
import Paper7.NativePublicNumberFiles
import Paper7.CircuitLanguageExactWidthSharpCountCalls
import Paper7.CircuitOracleWitnessTokenKernel

/-! Unwrap real one-bit records in original order. The number of
records is derived from the encoded file and every output bit is
read at its occupied physical position. -/
noncomputable section
namespace Paper7.NativeValueOracle.OrdinaryBatch
open NativeDfsControl NativeDfsControl.Files NativePhysicalSlots.Stream NativeBinary
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def unit_ (b:Bool):Files.Word:=[true,b,false]
theorem triples (xs:Files.Word):Preparation.Batch.encoded xs=xs.flatMap unit_:=by
  simp only [Preparation.Batch.encoded,Scratch.Map.media,Scratch.Map.records,List.flatMap_map];rfl

theorem cell (xs:Files.Word) (j:Fin xs.length):memory (Preparation.Batch.encoded xs) (↑(3*j.val+1):ℤ)=xs[j.val]:=by
  have h:=WitnessScript.block_at xs unit_ 3 (fun _ _=>rfl) j.val 1 j.isLt (by decide)
  rw [triples]
  change (((xs.flatMap unit_)[3*j.val+1]?).getD false)=_
  rw [Nat.mul_comm 3,h];rfl

theorem flatten:Prints Preparation.Batch.encoded id:=by
  let s:=Preparation.Batch.encoded
  let n:=fun x:Files.Word=>x.length
  have measured:Prints s (fun x=>tally (n x)):=by
    let div:=NativePublicNumbers.quotient_from s (fun x=>(s x).length) (fun _=>3) (fun _=>by change 0<3;decide)
      (copy s).length_ (constant s (tally 3))
    apply div.congr;intro x;apply congrArg tally;change (s x).length/3=x.length;rw [show (s x).length=3*x.length from Preparation.Batch.length x]
    exact Nat.mul_div_cancel_left _ (by decide)
  let bits:=fun (x:Files.Word) (j:ℕ)=>[x[j]?.getD false]
  let raw:=fun j:Σx:Files.Word,Fin (n x)=>pair (s j.1) (tally j.2.val)
  let ns:=fun j:Σx:Files.Word,Fin (n x)=>fun _:Fin 1=>j.2.val
  let pos:Term 1:=(Term.constant 3).times (.var 0) |>.plus (.constant 1)
  have parts:=copy raw
  have pre:=frame raw (by decide:1≤252) ns (fun j=>s j.1) (fun _=>parts.second) parts.first
  obtain ⟨D,o,f,C,e,clk,got⟩:=PermissionExposedSliceFile.ordinary (.empty:Family 1) (by decide) pos (.constant 1)
  have at_:Prints raw (fun j=>bits j.1 j.2.val):=by
    apply pre.raw clk;intro j;apply (got (ns j) (s j.1)).trans
    change view (memory (s j.1)) (3*j.2.val+1) 1=_
    rw [show view (memory (s j.1)) (3*j.2.val+1) 1=[memory (s j.1) (↑(3*j.2.val+1):ℤ)] from rfl,cell]
    simp only [bits,List.getElem?_eq_getElem j.2.isLt,Option.getD_some]
  apply Capped.totalize;apply (collected s n bits measured at_.computes).congr
  intro x;change (List.range x.length).flatMap (fun j=>[x[j]?.getD false])=x
  rw [←List.map_eq_flatMap];apply List.ext_getElem
  · simp
  · intro i l r;simp only [List.getElem_map,List.getElem_range,List.getElem?_eq_getElem r,Option.getD_some]

end Paper7.NativeValueOracle.OrdinaryBatch
#print axioms Paper7.NativeValueOracle.OrdinaryBatch.flatten

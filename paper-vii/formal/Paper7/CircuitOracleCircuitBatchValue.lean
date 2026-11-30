import Paper7.CircuitOracleCircuitBatchMachine

namespace Paper7.CircuitLanguages.Relativized.Counter.CircuitCount
open Preparation Probes Gates ReductionLanguages

theorem countFits (C : Gates.Circuit w) (A : Word→Bool):Nat.card (Gates.Coordinates.Accept C A)<2^(w+1):=by
  classical
  have cap:Nat.card (Gates.Coordinates.Accept C A)≤2^w:=
    (Nat.card_le_card_of_injective (Subtype.val : Gates.Coordinates.Accept C A→(Fin w→Bool)) Subtype.val_injective).trans_eq (by simp)
  exact cap.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
theorem decoded (a : Exponent) (r : Raw→Bool) (C : Gates.Circuit w) (ok:w≤(File.write C).length):
    let A:=(CircuitScheme.scheme a.ticks).oracle r
    ((digits w).map (CircuitScan.address a C)).map A=CircuitEncoding.Code.field (w+1) (Nat.card (Gates.Coordinates.Accept C A)):=by
  let A:=(CircuitScheme.scheme a.ticks).oracle r
  let v:=Nat.card (Gates.Coordinates.Accept C A)
  have bit (j : ℕ):A (CircuitScan.address a C j)=v.testBit j:=CircuitScheme.original a.ticks r ⟨w,C,some j⟩ ok
  have serial:((digits w).map (CircuitScan.address a C)).map A=BinaryCounter.serial v (w+1):=by
    rw [BinaryCounter.serial_eq,digits,ThinCount.indices,List.map_ofFn,List.map_ofFn]
    exact congrArg List.ofFn (funext (fun i=>by simp only [Function.comp_apply,bit,Nat.add_sub_cancel]))
  exact serial.trans (BinaryCounter.field v (w+1) (countFits C A))

theorem complete (a : Exponent) (r : Raw→Bool) (C : Gates.Circuit w) (ok:w≤(File.write C).length):
    let A:=(CircuitScheme.scheme a.ticks).oracle r;let M:=machine a;let x:=Fields.word (File.write C)
    let v:=Nat.card (Gates.Coordinates.Accept C A)
    ∃t≤total a x.1 (CircuitEncoding.Code.width w C.gates) w,let S:=M.execute A 0 (M.initial x) t
      M.command S=.halt ∧ S.head (result a)=w+1 ∧
      (∀z b,S.tape (result a) z b=RawWriter.sourceCell (Fields.word (CircuitEncoding.Code.field (w+1) v)) z b) ∧
        CircuitEncoding.Code.readNumber (w+1) (List.ofFn (fun i : Fin (w+1)=>S.tape (result a) (i.val:ℤ) 0))=some (v,[]):=by
  let A:=(CircuitScheme.scheme a.ticks).oracle r
  let v:=Nat.card (Gates.Coordinates.Accept C A)
  let s:=CircuitEncoding.Code.field (w+1) v
  obtain ⟨t,tt,stop,end_,tape⟩:=physical a C ok A
  have actual:=decoded a r C ok
  change ((digits w).map (CircuitScan.address a C)).map A=s at actual
  rw [actual] at tape
  have len:s.length=w+1:=CircuitEncoding.Code.field_length ..
  have received:List.ofFn (fun i : Fin (w+1)=>RawWriter.sourceCell (Fields.word s) (i.val:ℤ) 0)=s:=by
    have read:=Counter.reverse_output s.reverse
    simpa only [List.length_reverse,len,List.reverse_reverse,output_cells] using read
  refine ⟨t,tt,stop,?_,tape,?_⟩
  · simpa only [List.length_map,digits,ThinCount.indices,List.length_ofFn,Nat.cast_add,Nat.cast_one] using end_
  · change CircuitEncoding.Code.readNumber (w+1) (List.ofFn (fun i : Fin (w+1)=>(machine a).execute A 0 ((machine a).initial _) t |>.tape (result a) (i.val:ℤ) 0))=_
    rw [show (List.ofFn (fun i : Fin (w+1)=>(machine a).execute A 0 ((machine a).initial _) t |>.tape (result a) (i.val:ℤ) 0))=s from
      (congrArg List.ofFn (funext fun i=>tape (i.val:ℤ) 0)).trans received]
    simpa only [List.append_nil,s] using CircuitEncoding.Code.read_field (w+1) v (countFits C A) []
end Paper7.CircuitLanguages.Relativized.Counter.CircuitCount
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitCount.complete

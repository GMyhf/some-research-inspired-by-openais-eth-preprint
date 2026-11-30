import Paper7.CircuitOracleWitnessEditorSteps
import Paper7.CircuitOracleWitnessTokenKernel

namespace Paper7.CircuitLanguages.Relativized.WitnessEditor
open WordSimulation.MultiTape

def coded (q : Word):=q.flatMap (fun b=>[true,b])
theorem coded_size (q : Word):(coded q).length=2*q.length:=by
  induction q with | nil=>rfl | cons b q ih=>change (true::b::coded q).length=2*(q.length+1);simp only [List.length_cons,ih];omega

theorem coded_bits (q mask : Word) (i : ℕ) (inside:i<q.length):
    let x:=WitnessScript.encode q mask
    Bit x (2*i) true ∧ Bit x (2*i+1) q[i]:=by
  let f:=fun b : Bool=>[true,b]
  have first:=WitnessScript.block_at q f 2 (fun _ _=>rfl) i 0 inside (by decide)
  have second:=WitnessScript.block_at q f 2 (fun _ _=>rfl) i 1 inside (by decide)
  have a:2*i<(coded q).length:=by rw [coded_size];omega
  have b:2*i+1<(coded q).length:=by rw [coded_size];omega
  constructor
  · apply present_bit;change (coded q++_)[2*i]?=some true
    rw [List.getElem?_append_left a]
    simpa only [Nat.mul_comm i 2,Nat.add_zero,f] using first
  · apply present_bit;change (coded q++_)[2*i+1]?=some q[i]
    rw [List.getElem?_append_left b]
    simpa only [Nat.mul_comm i 2,f] using second

theorem copied (A : Word→Bool) (t : ℕ) (q mask : Word) (n : ℕ) (fit:n≤q.length):
    let x:=WitnessScript.encode q mask
    Goes A t (frame x [] [] 0 0 0 0) (2*n) (frame x (q.take n) [] 0 (2*n:ℕ) n 0):=by
  let x:=WitnessScript.encode q mask
  induction n with
  | zero=>rfl
  | succ n ih=>
    have low:n<q.length:=by omega
    have len:(q.take n).length=n:=by simp only [List.length_take,Nat.min_eq_left low.le]
    obtain ⟨flag,data_⟩:=coded_bits q mask n low
    have step_:=pair A (t+2*n) x (q.take n) (2*n) q[n] flag data_
    rw [len] at step_
    have path:=join (ih low.le) step_
    rw [List.take_succ_eq_append_getElem low]
    simpa only [Nat.mul_succ,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using path

theorem started (A : Word→Bool) (q mask : Word):
    let x:=WitnessScript.encode q mask
    Goes A 0 (machine.initial (Fields.word x)) (3*q.length+2) (frame x q [] 3 (2*q.length+1:ℕ) 0 0):=by
  let x:=WitnessScript.encode q mask
  have copy:=copied A 0 q mask q.length le_rfl
  rw [List.take_length] at copy
  have stop:Bit x (2*q.length) false:=by
    apply present_bit
    change (coded q++false::mask)[2*q.length]?=some false
    rw [←coded_size,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  have end_:=entered A (0+2*q.length) x q (2*q.length) stop
  change Goes A 0 (machine.initial (Fields.word x)) (3*q.length+2) _
  rw [initial]
  exact (show 2*q.length+(q.length+2)=3*q.length+2 by omega) ▸ join copy end_

end Paper7.CircuitLanguages.Relativized.WitnessEditor
#print axioms Paper7.CircuitLanguages.Relativized.WitnessEditor.started

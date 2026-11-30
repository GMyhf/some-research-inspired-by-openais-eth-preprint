import Paper7.CircuitOracleCircuitDigitCost
import Paper7.CircuitOracleCircuitBatchValue
import Paper7.CircuitOracleCircuitSAT

namespace Paper7.CircuitLanguages.Relativized.Counter.CircuitCount
open Preparation Probes ReductionLanguages

theorem sum_bound (f : ℕ→ℕ) (w H : ℕ) (each:∀j≤w,f j≤H):sum_ w f≤(w+1)*H:=by
  unfold sum_ digits ThinCount.indices
  rw [List.map_ofFn,List.sum_ofFn]
  apply le_trans (Finset.sum_le_sum (g:=fun _ : Fin (w+1)=>H) (fun i _=>each (w-i.val) (Nat.sub_le ..)))
  simp
def first (s : ℕ):=CircuitRecords.work s s s
theorem first_poly:PolyBound first:=by
  unfold first CircuitRecords.work CircuitScan.readFee WidthReader.price CircuitRecords.fee CircuitRecords.fieldFee BinaryCounter.fee BinaryCounter.digitFee
  repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul
theorem first_le (s B w : ℕ) (bb:B≤s) (ww:w≤s):CircuitRecords.work s B w≤first s:=by
  unfold first CircuitRecords.work CircuitScan.readFee WidthReader.price
  gcongr <;>exact CircuitRecords.monotone s ww

def factor (K D s : ℕ):=first s+9+64*(s+1)*CircuitScan.multiplier K D s
theorem factor_poly (K D : ℕ):PolyBound (factor K D):=by
  unfold factor
  exact (first_poly.add (PolyBound.constant 9)).add (((PolyBound.constant 64).mul (PolyBound.identity.add (PolyBound.constant 1))).mul (CircuitScan.multiplier_poly K D))

theorem rate (a : Exponent):∃K D,∀s B w,B≤s→w≤s→total a s B w≤K*(s+1)^D*2^(a.ticks w):=by
  obtain ⟨k,d,each⟩:=CircuitScan.charge_le a
  obtain ⟨K,D,q⟩:=factor_poly k d
  refine ⟨K,D,?_⟩
  intro s B w hb hw
  let e:=2^(a.ticks w)
  let m:=CircuitScan.multiplier k d s
  let u:=m*e
  have ones:1≤e:=Nat.one_le_two_pow
  have packet:packetSize s w≤(w+1)*(3*u):=by
    apply sum_bound
    intro j hj
    obtain ⟨one,sz,_,_⟩:=each s B w j hb hw (hj.trans hw)
    change 1≤u at one;change CircuitScan.size s j≤u at sz;omega
  have steam:streamSize a s w≤(w+1)*(3*u):=by
    apply sum_bound
    intro j hj
    obtain ⟨one,_,sz,_⟩:=each s B w j hb hw (hj.trans hw)
    change 1≤u at one;change addressSize a s w j≤u at sz;omega
  have mapped:mapFee a s B w≤(w+1)*(29*u):=by
    apply sum_bound
    intro j hj
    obtain ⟨one,sz,addr,tm⟩:=each s B w j hb hw (hj.trans hw)
    change 1≤u at one;change CircuitScan.size s j≤u at sz;change addressSize a s w j≤u at addr
    change CircuitScan.localTime a s B w j≤u at tm
    unfold Scratch.Map.charge
    omega
  have asked:askFee a s w≤(w+1)*(6*u):=by
    apply sum_bound
    intro j hj
    obtain ⟨one,_,sz,_⟩:=each s B w j hb hw (hj.trans hw)
    change 1≤u at one;change addressSize a s w j≤u at sz;omega
  have pre:=first_le s B w hb hw
  have rest:(w+1)*(41*u)≤(s+1)*(64*u):=Nat.mul_le_mul (by omega) (by omega)
  have raised:first s+9≤(first s+9)*e:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (first s+9) ones
  apply le_trans _ (Nat.mul_le_mul_right e (q s))
  change total a s B w≤(first s+9+64*(s+1)*m)*e
  have flat:total a s B w≤first s+9+(w+1)*(41*u):=by
    unfold total beforeFee
    nlinarith only [packet,steam,mapped,asked,pre]
  change (w+1)*(41*(m*e))≤(s+1)*(64*(m*e)) at rest
  change total a s B w≤first s+9+(w+1)*(41*(m*e)) at flat
  nlinarith only [flat,rest,raised]

theorem original (a : Exponent):∃K D,∀(r : Raw→Bool) {w : ℕ} (C : Gates.Circuit w),w≤(Gates.File.write C).length→
    let A:=(CircuitScheme.scheme a.ticks).oracle r;let M:=machine a;let x:=Fields.word (Gates.File.write C)
    let v:=Nat.card (Gates.Coordinates.Accept C A)
    ∃t≤K*(x.1+1)^D*2^(a.ticks w),let S:=M.execute A 0 (M.initial x) t
      M.command S=.halt ∧ S.head (result a)=w+1 ∧
      (∀z b,S.tape (result a) z b=RawWriter.sourceCell (Fields.word (CircuitEncoding.Code.field (w+1) v)) z b) ∧
        CircuitEncoding.Code.readNumber (w+1) (List.ofFn (fun i : Fin (w+1)=>S.tape (result a) (i.val:ℤ) 0))=some (v,[]):=by
  obtain ⟨K,D,bound⟩:=rate a
  refine ⟨K,D,?_⟩
  intro r w C ok
  obtain ⟨t,ht,counted⟩:=complete a r C ok
  exact ⟨t,ht.trans (bound _ _ _ (CircuitPad.header_fits C) ok),counted⟩
end Paper7.CircuitLanguages.Relativized.Counter.CircuitCount
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitCount.original


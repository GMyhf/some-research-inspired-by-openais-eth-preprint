import Paper7.CircuitOracleCompactPhysical
import Paper7.CircuitOracleCompactSize
import Paper7.CircuitOracleCircuitSAT
import Paper7.CircuitOraclePhysicalCall

namespace Paper7.CircuitLanguages.Relativized.CompactOutput
open WordSimulation.MultiTape CompactWords Gates Counter Probes ReductionLanguages

theorem yes (c : Circuit w) (A : Word→Bool):(∃x,c.value A x=true)↔∃y,(dense c).value A y=true:=by
  constructor
  · rintro ⟨x,h⟩;exact ⟨_,(CompactWords.value c A x).trans h⟩
  · rintro ⟨y,h⟩;let x:=(decomposed c A).symm (⟨y,h⟩,fun _=>false);exact ⟨x.val,x.property⟩
theorem ticks_le (a : Exponent) {u w : ℕ} (small:u≤w):a.ticks u≤a.ticks w:=by
  rw [a.rounded,a.rounded];exact Nat.ceil_le_ceil (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast small) a.signs.1.le)

def decider (a : Exponent):=Handoff.call transducer destination (CircuitScan.solver a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem decision (a : Exponent):∃K D,∀(r : Raw→Bool) {w : ℕ} (c : Circuit w),
    let A:=(CircuitScheme.scheme a.ticks).oracle r;let M:=decider a;let x:=Fields.word (File.write c)
    ∃t≤K*(x.1+1)^D*2^(a.ticks w),let S:=M.execute A 0 (M.initial x) t
      M.command S=.halt ∧ (M.readout S=true↔∃y,c.value A y=true):=by
  obtain ⟨p,e,print⟩:=physical
  obtain ⟨q,j,solver⟩:=CircuitScan.sat a
  let price:=fun s : ℕ=>p*(s+1)^e+1+q*(s+1)^j
  have poly:PolyBound price:=
    (((PolyBound.constant p).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow e)).add (PolyBound.constant 1)).add
      ((PolyBound.constant q).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow j))
  obtain ⟨K,D,cap⟩:=poly
  refine ⟨K,D,?_⟩;intro raw w c
  let C:=dense c
  let u:=(names c).length
  let x:=Fields.word (File.write c)
  let y:=Fields.word (File.write C)
  let A:=(CircuitScheme.scheme a.ticks).oracle raw
  let E:=2^(a.ticks w)
  obtain ⟨t,ht,stop,home,file⟩:=print c
  obtain ⟨s,hs,done,answer⟩:=solver raw C (bounded c)
  obtain ⟨τ,bd,halt,verdict⟩:=Handoff.called transducer destination (CircuitScan.solver a) A x y t s stop home file done
  have shrunk:y.1≤x.1:=size_bound c
  have expo:2^(a.ticks u)≤E:=Nat.pow_le_pow_right (by decide) (ticks_le a (dense_width c))
  have clock:s≤q*(x.1+1)^j*E:=hs.trans (Nat.mul_le_mul (Nat.mul_le_mul_left q (Nat.pow_le_pow_left (Nat.add_le_add_right shrunk 1) j)) expo)
  have prep:t+1≤(p*(x.1+1)^e+1)*E:=le_trans (Nat.add_le_add_right ht 1)
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (p*(x.1+1)^e+1) (show 1≤E from Nat.one_le_two_pow))
  have total:τ≤price x.1*E:=by
    change _≤(p*(x.1+1)^e+1+q*(x.1+1)^j)*E;rw [Nat.add_mul];exact bd.trans (Nat.add_le_add prep clock)
  refine ⟨τ,total.trans (Nat.mul_le_mul_right E (cap x.1)),halt,?_⟩
  exact (Iff.of_eq (congrArg (fun b : Bool=>b=true) verdict)).trans (answer.trans (yes c A).symm)

end Paper7.CircuitLanguages.Relativized.CompactOutput
#print axioms Paper7.CircuitLanguages.Relativized.CompactOutput.decision





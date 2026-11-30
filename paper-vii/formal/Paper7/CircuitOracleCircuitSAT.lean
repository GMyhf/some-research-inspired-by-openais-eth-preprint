import Paper7.CircuitOracleCircuitRuntime

namespace Paper7.CircuitLanguages.Relativized.Counter.CircuitScan
open Preparation Gates Probes ReductionLanguages

def solver (a : Exponent):=(body a none).ask
theorem sat (a : Exponent):∃K D,∀ (r : Raw→Bool) {w : ℕ} (C : Gates.Circuit w),w≤(File.write C).length→
    let A:=(CircuitScheme.scheme a.ticks).oracle r
    let M:=solver a
    let x:=Fields.word (File.write C)
    ∃t≤K*(x.1+1)^D*2^(a.ticks w),let S:=M.execute A 0 (M.initial x) t
      M.command S=.halt ∧ (M.readout S=true↔∃y,C.value A y=true):=by
  classical
  obtain ⟨K,D,bound⟩:=CircuitPad.rate a
  refine ⟨K,D,?_⟩
  intro r w C ok
  let s:=(File.write C).length
  let A:=(CircuitScheme.scheme a.ticks).oracle r
  have hB:=CircuitPad.header_fits C
  have hn:1≤s:=by
    unfold s File.write
    simp only [Fields.unary,List.length_append,List.length_replicate,List.length_singleton]
    omega
  have local_:=bound s (CircuitEncoding.Code.width w C.gates) w 1 s le_rfl hB ok hn
  obtain ⟨t,ht,halt,result⟩:=submitted a none C r ok
  refine ⟨t,ht.trans local_,halt,?_⟩
  unfold solver
  rw [result]
  simp only [Payload.select,bne_iff_ne,←Nat.pos_iff_ne_zero,Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨y,hy⟩⟩,_⟩;exact ⟨y,hy⟩
  · rintro ⟨y,hy⟩;exact ⟨⟨⟨y,hy⟩⟩,inferInstance⟩
end Paper7.CircuitLanguages.Relativized.Counter.CircuitScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitScan.sat


import Paper7.NativeBarrierRootParameters

namespace Paper7.NativeBarrierFamily.Source
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem original_cost:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀i:Input_,
    ∃t≤A*(i.1.h+1)^e,FileCall.Returns D o (Fields.word (source i))
      (Fields.word (NativeBarrierFamily.root i.1 i.2).answer) t (A*(i.1.h+1)^e):=by
  obtain ⟨D,o,B,e,run_⟩:=original
  refine ⟨D,o,B*4^e,e,?_⟩
  intro i
  have size:(source i).length+1≤4*(i.1.h+1):=by rw [source_length];omega
  have cap:B*((source i).length+1)^e≤B*4^e*(i.1.h+1)^e:=calc
    B*((source i).length+1)^e≤B*(4*(i.1.h+1))^e:=
      Nat.mul_le_mul_left B (Nat.pow_le_pow_left size e)
    _=B*4^e*(i.1.h+1)^e:=by rw [mul_pow];ring
  obtain ⟨t,ht,ok⟩:=run_ i
  exact ⟨t,ht.trans cap,space_mono ok cap⟩

end Paper7.NativeBarrierFamily.Source
#print axioms Paper7.NativeBarrierFamily.Source.original_cost

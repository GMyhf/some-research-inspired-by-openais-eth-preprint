import Paper7.NativeBarrierCompactWriter
import Paper7.NativeBarrierCompactRank

/-! One fixed ordinary machine produces the complete compact file
from the original h and switch bits. Its collector visits every
physical wire in the explicit radix order and retains every record. -/
noncomputable section
namespace Paper7.NativeBarrierCompact
open NativeBarrierFamily NativeBarrierGeometry NativeDfsControl NativeDfsControl.Files NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes

def reply (i:Input_) (j:ℕ):Word:=
  if h:j<count i.1 then Query.output ⟨i,⟨j,h⟩⟩ else []

theorem recorded (i:Input_):NativeDfsBatch.collected (reply i) (count i.1)=records i:=by
  unfold NativeDfsBatch.collected records
  rw [List.ofFn_eq_map,←List.flatMap_def,←List.map_coe_finRange (count i.1),List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  simp only [reply,dif_pos j.isLt]
  rfl

theorem count_file:Prints Source.source (fun i=>tally (count i.1)):=
  Source.mass_file.congr (fun i=>congrArg tally (count_mass i.1).symm)

theorem records_file:Computes Source.source records:=by
  have query:Computes (fun q:Σi:Input_,Fin (count i.1)=>pair (Source.source q.1) (tally q.2.val))
      (fun q=>reply q.1 q.2.val):=by
    have one:=Writer.record_file.computes.reindex (fun q:Σi:Input_,Fin (count i.1)=>Query.mk q.1 q.2)
    apply one.congr
    intro q
    simp only [reply,dif_pos q.2.isLt]
    rfl
  have collected:=Computes.batch Source.source (fun i=>count i.1) reply (fun i=>count_positive i.1) query
  have start:Prints Source.source (fun i=>pair (Source.source i) (tally (count i.1))):=
    (copy Source.source).both count_file
  exact (start.computes.then_ collected).congr recorded

theorem original_file:Computes Source.source file:=(copy Source.source).computes.both records_file

theorem original_cost:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀i:Input_,
    ∃t≤A*(i.1.h+1)^e,FileCall.Returns D o
      (Fields.word (Source.source i)) (Fields.word (file i)) t (A*(i.1.h+1)^e):=by
  have complete:=original_file
  unfold Computes at complete
  obtain ⟨D,o,B,e,run_⟩:=complete
  refine ⟨D,o,B*4^e,e,?_⟩
  intro i
  obtain ⟨t,ht,ok⟩:=run_ i
  have bound:B*((Source.source i).length+1)^e≤(B*4^e)*(i.1.h+1)^e:=by
    rw [Source.source_length]
    calc
      B*(4*i.1.h+1+1)^e≤B*(4*(i.1.h+1))^e:=
        Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by omega) e)
      _=(B*4^e)*(i.1.h+1)^e:=by rw [mul_pow];ring
  exact ⟨t,ht.trans bound,space_mono ok bound⟩

end Paper7.NativeBarrierCompact
#print axioms Paper7.NativeBarrierCompact.original_file
#print axioms Paper7.NativeBarrierCompact.original_cost

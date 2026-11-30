import Paper7.CircuitBlocksNoInterfaceOwner

namespace Paper7.CircuitBlocks.Boundary.NoInterface
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionExposedPublicPowers
open QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open Emit

theorem normalized_owner:∃D:Decider,∃i:Fin D.k,∃f:Input→Input,∃C d:ℕ,PrintsWithin D i f (fun n=>C*(n+1)^d) ∧
    ∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g),b≤w+g→
      f (withNumbers w g b (sourceFile O p o))=Fields.word (bare O p o++Code.field (Code.width w g) (O.gate o).val):=by
  let N:Term 5:=.var 0;let base:=powerBase N;let cap:=PermissionExposedPublicPowers.top base N
  let op:=ownerPlan N (.var 2) (.var 3) (.var 4)
  obtain ⟨D,i,f,C,d,run_,written⟩:=physical (by decide:5≤252) (family base N) op (succT N) cap
  refine ⟨D,i,f,C,d,run_,?_⟩;intro w g b O p o labels
  let src:=sourceFile O p o;let v:=values src.length w g b (Code.width w g);let m:=memory src
  let next:=rows 0 m ((family base N).rows v)
  obtain ⟨grid,keep⟩:=power_grid base N v m
  have low:N.eval v≤base.eval v:=by rw [power_base];omega
  have bounded:base.eval v≤cap.eval v:=Nat.le_add_right .. 
  have computed:=chosen_owner N (.var 2) (.var 3) (.var 4) v next (cap.eval v) ((succT N).eval v) O p o labels
    rfl rfl rfl rfl le_rfl (low.trans bounded) grid (fun j h=>keep j (h.trans_le low))
  have wrote:=written v src (show 0<N.eval v+1 from Nat.zero_lt_succ _)
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (wrote.trans computed))

theorem original_owner:∃D:Decider,∃i:Fin D.k,∃f:Input→Input,∃C d:ℕ,PrintsWithin D i f (fun n=>C*(n+1)^d) ∧
    ∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g),b≤w+g→interfaces O p=0→
      f (Fields.word (bare O p o))=Fields.word (BlockEntry.bareQuery O p (O.gate o) o (fun _=>false)):=by
  obtain ⟨D,i,f,C,d,first_,read⟩:=normalize
  obtain ⟨A,l,g,K,h,second_,owner⟩:=normalized_owner
  obtain ⟨B,e,cost⟩:=PermissionExposedPairFilter.compose_poly first_ second_
  refine ⟨call D i A,slot i l,g∘f,B,e,cost,?_⟩;intro w g b O p o fit zero
  have start:f (Fields.word (bare O p o))=withNumbers w g b (sourceFile O p o):=by simpa [bare] using read O p o []
  have empty_:List.ofFn (fun _:Fin (BlockEntry.arity O p (O.gate o))=>false)=[]:=by
    apply List.eq_nil_of_length_eq_zero;rw [List.length_ofFn];exact arity_zero O p zero (O.gate o)
  rw [Function.comp_apply,start,owner O p o fit,BlockEntry.bareQuery,BlockEntry.query,empty_,List.append_nil,bare,List.append_assoc]

end Paper7.CircuitBlocks.Boundary.NoInterface
#print axioms Paper7.CircuitBlocks.Boundary.NoInterface.original_owner


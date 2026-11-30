import Paper7.CircuitBlocksBoundaryOriginalLengths
import Paper7.AlgebraPermissionExposedOriginalCount

namespace Paper7.CircuitBlocks.Boundary.Emit
open Source SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionExposedPublicPowers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def withNumbers (w g b:ℕ) (xs:List Bool):Input:=RawFamily.binarySource (by decide:5≤252) (values xs.length w g b (Code.width w g)) xs

theorem normalize:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun n=>C*(n+1)^e) ∧
    ∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g) (tail:List Bool),
      f (Fields.word ((Fields.unary b++(sourceFile O p o++tail))))=withNumbers w g b (sourceFile O p o++tail):=by
  let n:Term 1:=.var 0;let base:=powerBase n;let cap:=top base n
  obtain ⟨D,o,f,C,e,run_,write⟩:=plain_plan (family base n) (readParams n) (succT n) cap
  refine ⟨D,o,f,C,e,run_,?_⟩;intro w g b O p out tail
  let xs:=(Fields.unary b++(sourceFile O p out++tail));let input_:=Fields.word xs;let v:=fun _:Fin 1=>input_.1
  let m:=memory xs;let mid:=rows 0 m ((family base n).rows v)
  have sz:n.eval v=xs.length:=rfl
  obtain ⟨grid,keep⟩:=power_grid base n v m
  have low:n.eval v≤base.eval v:=by rw [power_base];omega
  have initial:=general_header O p out tail mid (fun j hj=>keep j (by rw [←sz] at hj;omega))
  have high:base.eval v≤cap.eval v:=by change base.eval v≤base.eval v+_;omega
  have text:=parsed n v mid (cap.eval v) ((succT n).eval v) w g b ((sourceFile O p out++tail)) (by rwa [sz]) grid le_rfl high
  have clock:=write input_ (show 0<n.eval v+1 from Nat.zero_lt_succ _)
  have bytes:Fields.bits input_=xs:=Fields.bits_word _
  rw [bytes] at clock
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word (clock.trans text)).trans (Fields.word_bits _))


def dark (_:Fin n):Bool:=false
theorem blanks (x:Bool) (on_:x∈choices (@dark n) dark):x=false:=by
  rcases List.mem_flatMap.mp on_ with ⟨j,_,hit⟩
  have row:signRow (@dark n) dark j=[false,false]:=by simp [signRow,bitAt,dark]
  rw [row] at hit;simpa using hit

theorem extra_zeros (xs:List Bool) (n:ℕ):memory (xs++choices (@dark n) dark)=memory xs:=by
  let tail:=choices (@dark n) dark
  funext z
  by_cases neg:z<0
  · rw [memory_blank _ _ (Or.inl neg),memory_blank _ _ (Or.inl neg)]
  have cast_:(z.toNat:ℤ)=z:=Int.toNat_of_nonneg (by omega)
  let i:=z.toNat
  by_cases low:i<xs.length
  · simpa only [i,cast_] using source_prefix xs tail i low
  · let j:=i-xs.length;have p:xs.length+j=i:=by dsimp only [j];omega
    have second_:=PermissionExposedOriginalCount.appended xs tail j
    rw [p] at second_
    have clear:memory tail j=false:=by
      by_cases inside:j<tail.length
      · rw [memory_at tail ⟨j,inside⟩];exact blanks _ (List.get_mem ..)
      · exact memory_blank _ _ (Or.inr (by omega))
    have s:(i:ℤ)=z:=cast_
    rw [←s,show memory (xs++choices (@dark n) dark) i=memory tail j from second_,clear,memory_blank _ _ (Or.inr (by omega))]

def padded (N W G K:Term k):=N.plus (((W.plus G).times K).times (.constant 8))
def bareWork:Family 5:=prepare (padded (.var 0) (.var 1) (.var 2) (.var 3)) (.var 1) (.var 2) (.var 3) (.var 4)
def bareArgs:Bank (Term 5):=arrangement (padded (.var 0) (.var 1) (.var 2) (.var 3)) (.var 1) (.var 2) (.var 3) (.var 4)

theorem topology_work:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun n=>C*(n+1)^e) ∧
    ∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g),b≤2^Code.width w g→
      f (withNumbers w g b (sourceFile O p o))=Fields.word (Source.file O p dark dark):=by
  obtain ⟨D,o,f,C,e,run_,write⟩:=physical (by decide:5≤252) bareWork (display bareArgs) (succT bareArgs.limit) (top bareArgs.powers bareArgs.limit)
  refine ⟨D,o,f,C,e,run_,?_⟩;intro w g b O p out fit
  let xs:=sourceFile O p out;let v:=values xs.length w g b (Code.width w g);let A:Term 5:=padded (.var 0) (.var 1) (.var 2) (.var 3)
  have bound: (input O p out dark dark).length≤A.eval v:=by
    have h:=input_bound O p out dark dark
    have dim:A.eval v=xs.length+(w+g)*b*8:=by
      dsimp only [A,padded,Term.plus,Term.eval,Bin.eval];rw [Term.times_value,Term.times_value];rfl
    rw [dim];simpa only [Nat.mul_comm 8 ((w+g)*b)] using h
  have ok:=prepared A (.var 1) (.var 2) (.var 3) (.var 4) v O p out dark dark rfl rfl rfl rfl fit bound
  have file_:=displayed bareArgs v _ _ _ O p dark dark ok
  change text_ _ (rows 0 (memory (xs++choices dark dark)) (bareWork.rows v)) _ (display bareArgs) v=_ at file_
  rw [extra_zeros] at file_
  have actual:=write v xs (show 0<bareArgs.limit.eval v+1 from Nat.zero_lt_succ _)
  change f (RawFamily.binarySource _ v xs)=Fields.word _
  rw [←Fields.word_bits (f _)];exact congrArg Fields.word (actual.trans file_)

theorem bare_geometry:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun n=>C*(n+1)^e) ∧
    ∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g),b≤w+g→
      f (Fields.word (bare O p o))=Fields.word (Source.file O p dark dark):=by
  obtain ⟨D,a,f,C,e,pf,first⟩:=normalize
  obtain ⟨M,b,g,K,d,pg,last⟩:=topology_work
  obtain ⟨A,l,steps⟩:=PermissionExposedPairFilter.compose_poly pf pg
  refine ⟨call D a M,slot a b,g∘f,A,l,steps,?_⟩;intro w t k O p out h
  have fit:k≤2^Code.width w t:=by have:=Code.room w t;omega
  have init_:=first O p out [];rw [List.append_nil] at init_
  exact (congrArg g init_).trans (last O p out fit)

end Paper7.CircuitBlocks.Boundary.Emit
#print axioms Paper7.CircuitBlocks.Boundary.Emit.bare_geometry


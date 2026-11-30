import Paper7.CircuitBlocksD2EnvelopeReturn
import Paper7.CircuitBlocksD2ReplyRow

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open NativeBinary NativePhysicalSlots.Stream CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CircuitLanguages.Relativized.Counter WordSimulation.MultiTape CounterCode.Stmt.Emitter

def rootRow:=replyPlan ((.var 0):Term 3) (.var 1) (.var 2) (.var 1)
def rootSpace:Term 3:=((Term.var 1).times (.var 2)).times (.var 0)
def rootTick:Term 3:=((Term.var 0).plus (.var 1)).plus (.constant 1)

theorem same_fields (p ell:ℕ) (c:ℕ→ℕ):
    NativeMoment.indexFile p ell (padded ell c)=NativeMoment.indexFile p ell c:=by
  unfold NativeMoment.indexFile NativeMoment.blocks;apply List.flatMap_congr;intro j mem
  rw [padded,if_pos (List.mem_range.mp mem)]

theorem ground_row:∃E:Decider,∃o:Fin E.k,∃f:Input→Input,∃K d:ℕ,PrintsWithin E o f (fun n=>K*(n+1)^d) ∧
    ∀(p ell rank:ℕ) (xs:List Bool) (c:ℕ→ℕ),0<rank→firstWords (memory xs) p ell rank c→
      f (RawFamily.binarySource (by decide:3≤252) (NativeD2ReplySource.parameters p ell rank) xs)=
        Fields.word (NativeMoment.indexFile p ell c):=by
  obtain ⟨D,a,f,K,d,run_,write⟩:=physical (by decide:3≤252) .empty rootRow rootTick rootSpace
  refine ⟨D,a,f,K,d,run_,?_⟩;intro p ell rank xs c pos correct
  let z:=NativeD2ReplySource.parameters p ell rank
  have t:rootTick.eval z=p+ell+1:=rfl
  have h:rootSpace.eval z=ell*rank*p:=by rw [rootSpace,Term.times_value,Term.times_value];rfl
  have bits:=write z xs (t ▸ Nat.zero_lt_succ _)
  change Fields.bits (f (RawFamily.binarySource _ z xs))=text_ (rootTick.eval z) (memory xs) (rootSpace.eval z) rootRow z at bits
  rw [t,h] at bits
  have data_:=reply_stream ((.var 0):Term 3) (.var 1) (.var 2) (.var 1) z (memory xs) c pos correct
  change text_ (p+ell+1) (memory xs) (ell*rank*p) rootRow z=NativeMoment.indexFile p ell (padded ell c) at data_
  rw [same_fields] at data_
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (bits.trans data_))

theorem ground_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃K e:ℕ,PrintsWithin D o f (fun n=>K*(n+1)^e) ∧
    ∀(p ell rank:ℕ) (xs trail:List Bool) (c:ℕ→ℕ),0<rank→firstWords (memory xs) p ell rank c→
      f (Fields.word (Tagged.pairWord xs (envelope p ell rank trail)))=Fields.word (NativeMoment.indexFile p ell c):=by
  obtain ⟨D,a,f,C,i,first_,unsealed⟩:=return_file
  obtain ⟨E,b,g,H,j,second_,print_⟩:=ground_row
  obtain ⟨K,e,full⟩:=PermissionExposedPairFilter.compose_poly first_ second_
  refine ⟨_,_,_,K,e,full,?_⟩;intro p ell rank xs trail c positive actual
  change g (f _)=_;rw [unsealed,print_ p ell rank xs c positive actual]

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.ground_file


import Paper7.CircuitBlocksD2PrimeRequests

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open NativeBinary NativePhysicalSlots.Stream CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def commandArgs (B M l r n:ℕ):Fin 5→ℕ:=![B,M,l,r,n]
def original (B M l r:ℕ) (xs:List Bool):Input:=RawFamily.binarySource (by decide:5≤252) (commandArgs B M l r xs.length) xs
def listScript:=listPlan ((.var 0):Term 5) (.var 1) (.var 2) (.var 3) (.var 4)
def listReserve:=reserve ((.var 0):Term 5) (.var 1) (.var 2) (.var 3) (.var 4)

theorem request_file:∃D:Decider,∃a:Fin D.k,∃f:Input→Input,∃K d:ℕ,PrintsWithin D a f (fun n=>K*(n+1)^d) ∧
    ∀(B M l r:ℕ) (xs:List Bool),f (original B M l r xs)=Fields.word (requests B M l r xs):=by
  obtain ⟨D,a,f,K,d,run_,printed⟩:=physical (by decide:5≤252) .empty listScript listReserve (.var 4)
  refine ⟨D,a,f,K,d,run_,?_⟩;intro B M l r xs
  let v:=commandArgs B M l r xs.length
  have pos:0<listReserve.eval v:=by change 0< _+2;omega
  have bits:=printed v xs pos
  have data:=list_ ((.var 0):Term 5) (.var 1) (.var 2) (.var 3) (.var 4) v xs rfl
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (bits.trans data))

theorem prime_mem (B q:ℕ):q∈primes B↔q<NativeD2ReplySource.count B ∧ q.Prime ∧ q≠2:=by
  simp only [primes,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem prime_unique (B:ℕ):(primes B).Nodup:=List.Nodup.filter _ List.nodup_range

theorem batch_clock (B M l r:ℕ) (xs:List Bool) (reply:ℕ→List Bool) (cost:ℕ→ℕ):
    Scratch.Map.spent (fun q=>Fields.bits (source M l r q xs)) reply cost (primes B)+
        (Scratch.Map.media reply (primes B)).length+2=
      ((primes B).map (fun q=>7*(source M l r q xs).1+6*cost q+4*(reply q).length+15)).sum+2:=by
  unfold Scratch.Map.spent Scratch.Map.media
  induction primes B with
  | nil=>rfl
  | cons q qs ih=>
    simp only [List.map_cons,List.sum_cons,Scratch.Map.records,List.flatMap_cons,List.length_append,
      Scratch.Map.record,Scratch.Map.pairs_size,List.length_singleton,Fields.bits,List.length_ofFn,Scratch.Map.charge] at *
    omega

theorem actual_batch (D:Decider) (a:Fin D.k) (B M l r:ℕ) (xs:List Bool) (reply:ℕ→List Bool) (cost:ℕ→ℕ)
    (d1:∀q<NativeD2ReplySource.count B,q.Prime→q≠2→
      Scratch.Map.Valid D a (fun q=>Fields.bits (source M l r q xs)) reply cost q):
    ∃t,t≤((primes B).map (fun q=>7*(source M l r q xs).1+6*cost q+4*(reply q).length+15)).sum+2 ∧
      let E:=Scratch.Map.device D a;let end_:=run E.machine (E.initial (Fields.word (requests B M l r xs))) t
      E.stopped end_ ∧ end_.head (Scratch.Map.output D a)=0 ∧
      ∀z b,end_.tape (Scratch.Map.output D a) z b=Relativized.RawWriter.sourceCell (Fields.word (Scratch.Map.media reply (primes B))) z b:=by
  obtain ⟨t,clock,finished⟩:=Scratch.Map.executes D a (primes B) (fun q=>Fields.bits (source M l r q xs)) reply cost (by
    intro q member;obtain ⟨lt,prime,odd⟩:=(prime_mem B q).mp member;exact d1 q lt prime odd)
  rw [batch_clock] at clock;exact ⟨t,clock,finished⟩

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.request_file
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.actual_batch


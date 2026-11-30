import Paper7.BackdoorPhysicalDenseSource
import Paper7.CircuitBlocksLocalStandardFile

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafFile
open CircuitBlocks.Boundary CircuitBlocks.Boundary.BlockEntry RankReduction RankReduction.Physical
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter

def issued (D:Decider) (o:Fin D.k) (paid:∃A e:ℕ,∀(n:ℕ) (qs:List (Poly n)),∃t,t≤A*(n+qs.length+1)^e ∧
    let R:=run D.machine (D.initial (dense qs)) t
    D.stopped R ∧ R.head o=0 ∧ ∀z b,R.tape o z b=RawWriter.sourceCell (Fields.word (Relay.binary (Relay.exchange (Tape.summary (reduce n qs))))) z b):Relay.Producer:=
  ⟨D.q,D.k,D.machine,fun _ qs=>D.initial (dense qs),o,fun _ _ _=>rfl,paid⟩

def outputDigits (qs:List (Poly n)):=BitStream.low ((Relay.residual (reduce n qs)).1+1) (zeroSet qs).card []

def Saved (D:Decider) (a:Fin D.k) (qs:List (Poly n)) (t W:ℕ):Prop:=
  let F:=Walsh.Exported.routine;let M:=Relay.Chain.machine F D.machine a;let I:=Relay.Chain.boot F a (D.initial (dense qs))
  EntryExtract.File (Relay.Chain.output F D.k) 0 M I t W (outputDigits qs)

/-- An ordinary machine starts with one original coefficient file. Its polynomial space
covers every clock, and its true running time has the rank of the reduced equations. -/
theorem solved:∃D:Decider,∃a:Fin D.k,∃C e:ℕ,∀{n:ℕ} (qs:List (Poly n)),
    let W:=C*(n+qs.length+1)^e
    ∃t,t≤2^Relay.degreeRank (reduce n qs)*W ∧ Saved D a qs t W:=by
  obtain ⟨D,a,f,C,e,prints,file⟩:=preparation
  have gen:∃A d:ℕ,∀(n:ℕ) (qs:List (Poly n)),∃t,t≤A*(n+qs.length+1)^d ∧
      let R:=run D.machine (D.initial (dense qs)) t
      D.stopped R ∧ R.head a=0 ∧ ∀z b,R.tape a z b=RawWriter.sourceCell (Fields.word (Relay.binary (Relay.exchange (Tape.summary (reduce n qs))))) z b:=by
    refine ⟨C*64^e,3*e,?_⟩;intro n qs
    obtain ⟨t,le,halt,home,bytes⟩:=prints (dense qs)
    have fit:=Nat.mul_le_mul_left C (Nat.pow_le_pow_left (dense_bound qs) e)
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.mul_assoc] at fit
    rw [file] at bytes;exact ⟨t,le.trans fit,halt,home,bytes⟩
  let P:=issued D a gen
  obtain ⟨K,d,exec⟩:=Relay.compute P Walsh.Exported.routine Walsh.Exported.spec Walsh.Exported.solves
  obtain ⟨A,g,poly⟩:=(exportFee K d).polynomial
  refine ⟨D,a,A,g,?_⟩;intro n qs
  let s:=n+qs.length;let W:=K*(s+1)^d;let w:=A*(s+1)^g;let rank_:=Relay.degreeRank (reduce n qs)
  let F:=Walsh.Exported.routine;let M:=Relay.Chain.machine F D.machine a;let I:=Relay.Chain.boot F a (D.initial (dense qs));let dst:=Relay.Chain.output F D.k
  let bs:=outputDigits qs
  have len:bs.length=(Relay.residual (reduce n qs)).1+1:=by simp only [bs,outputDigits,BitStream.low_length,List.length_nil,Nat.add_zero]
  have short:bs.length≤n+1:=len.le.trans (Nat.add_le_add_right (Relay.size_bounds qs (reduce n qs)).1 1)
  obtain ⟨t,clock,run_⟩:=exec n qs
  have old:Relay.Loader.Answer M I dst 0 t W 1 (bs.length+1+bs.length) (Walsh.Exported.word bs):=by rw [len];exact run_
  have at0:∀i,I.head i=0:=by
    intro k;change ((Relay.Chain.send F a).lookup k).elim 0 (D.initial (dense qs)).head=0
    cases (Relay.Chain.send F a).lookup k <;>rfl
  obtain ⟨u,le,phys⟩:=EntryExtract.joined dst 0 M I t W bs at0 old
  have charge:W+1+(3*bs.length+4)≤w:=by
    apply le_trans _ (poly s)
    change W+1+(3*bs.length+4)≤(termFee K d).eval s+(3*s+8)
    rw [fee_value];have ns:n≤s:=Nat.le_add_right ..;change W+1+(3*bs.length+4)≤W+(3*s+8);omega
  have nonzero:0<2^rank_:=pow_pos (by decide) _
  have addend:=Nat.le_mul_of_pos_left (1+(3*bs.length+4)) nonzero
  have total:u≤2^rank_*(W+(1+(3*bs.length+4))):=by
    change t≤2^rank_*W at clock;rw [Nat.mul_add];omega
  refine ⟨u,total.trans (Nat.mul_le_mul_left _ (by omega : W+(1+(3*bs.length+4))≤w)),?_⟩
  obtain ⟨space,rest⟩:=phys;refine ⟨?_,rest⟩;intro j hj i
  have safe:=space j hj i;let pos:=(run (EntryExtract.joint dst 0 M) (EntryExtract.begin_ dst 0 I) j).head i
  change -((W+(3*bs.length+4):ℕ):ℤ)≤pos ∧ pos≤((W+(3*bs.length+4):ℕ):ℤ) at safe
  change -(w:ℤ)≤pos ∧ pos≤(w:ℤ);omega

end Paper7.QuadraticVerifier.BackdoorCount.LeafFile
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafFile.solved


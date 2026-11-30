import Paper7.CircuitBlocksLocalExtractJoined
import Paper7.CircuitBlocksLocalOriginal

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.RankReduction.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

noncomputable def amount (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool):ℕ:=
  (localCount O p o j (fun q=>Y (portOrder O p j q))).toNat

def exportFee (C e:ℕ):Fee:=.add (termFee C e) (.add (.mul (.fixed 3) .input) (.fixed 8))

def Saved (D:Decider) (a:Fin D.k) (input_:List Bool) (t width:ℕ) (xs:List Bool):Prop:=
  let old:=Relay.Chain.machine engine2 D.machine a;let I:=Relay.Chain.boot engine2 a (D.initial (Fields.word input_))
  EntryExtract.File (Relay.Chain.output engine2 D.k) 0 old I t width xs

theorem standard_entry:∃D:Decider,∃a:Fin D.k,∃C e:ℕ,∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool),b≤w+g→
    let S:=(Code.write (GateQueries.circuit p o)).length;let I:=interfaces O p;let W:=C*(S+w+I+1)^e
    ∃t,t≤2^hidden O p j*W ∧ Saved D a (bareQuery O p j o Y) t W (BitStream.low (w+1) (amount O p j o Y) []):=by
  obtain ⟨D,a,K,d,go⟩:=original_entry
  obtain ⟨C,e,poly⟩:=(exportFee K d).polynomial
  refine ⟨D,a,C,e,?_⟩;intro w g b O p j o Y labels
  let s:=(Code.write (GateQueries.circuit p o)).length;let i:=interfaces O p;let n:=s+w+i
  let W:=K*(n+1)^d;let h:=hidden O p j;let S:=(exportFee K d).eval n
  let F:=engine2;let M:=Relay.Chain.machine F D.machine a;let dst:=Relay.Chain.output F D.k
  let word:=bareQuery O p j o Y;let J:=Relay.Chain.boot F a (D.initial (Fields.word word))
  let xs:=BitStream.low (w+1) (amount O p j o Y) []
  have len:xs.length=w+1:=by simp [xs,BitStream.low_length]
  obtain ⟨t,time,worked⟩:=go O p j o Y labels
  have counted:Relay.Loader.Answer M J dst 0 t W 1 (xs.length+1+xs.length) (Walsh.Exported.word xs):=by rw [len];exact worked
  have home:∀i,J.head i=0:=by
    intro k;change ((Relay.Chain.send F a).lookup k).elim 0 (D.initial (Fields.word word)).head=0
    cases (Relay.Chain.send F a).lookup k <;>rfl
  obtain ⟨u,total,done_⟩:=EntryExtract.joined dst 0 M J t W xs home counted
  have wp:W+3*w+8≤S:=by
    have nv:w≤n:=by dsimp only [n];omega
    change W+3*w+8≤(termFee K d).eval n+(3*n+8);rw [fee_value];change W+3*w+8≤W+(3*n+8);omega
  have extra:0<2^h:=pow_pos (by decide) _
  have grow:1+(3*xs.length+4)≤2^h*(1+(3*xs.length+4)):=Nat.le_mul_of_pos_left _ extra
  have bound:u≤2^h*(W+(1+(3*xs.length+4))):=by
    rw [Nat.mul_add];change t≤2^h*W at time;omega
  have mem:W+(1+(3*xs.length+4))≤C*(n+1)^e:=(by rw [len];omega : W+(1+(3*xs.length+4))≤S).trans (poly n)
  refine ⟨u,bound.trans (Nat.mul_le_mul_left _ mem),?_⟩
  obtain ⟨cells,stop,end_,data⟩:=done_
  refine ⟨?_,stop,end_,data⟩
  intro z hz i;have exact_:=cells z hz i;let k:=(run (EntryExtract.joint dst 0 M) (EntryExtract.begin_ dst 0 J) z).head i
  change -((C*(n+1)^e:ℕ):ℤ)≤k ∧ k≤((C*(n+1)^e:ℕ):ℤ)
  change -((W+(3*xs.length+4):ℕ):ℤ)≤k ∧ k≤((W+(3*xs.length+4):ℕ):ℤ) at exact_
  exact ⟨by omega,by omega⟩

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.standard_entry


import Paper7.CircuitBlocksRaceListing
import Paper7.CircuitBlocksRaceSublinear

/-! A single complete D3 race, from original listed partitions through
actual default construction to the fastest complete correct answer. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment.Race
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] FileCall.Returns

theorem complete:
    ∃alg:Fin 2→Routine,Nonempty (Methods alg) ∧ ∃L l:ℕ,
      (∀(c:Core) (x:Candidate c),∃t,(alg x.entry.method).takes x.entry.input c.answer t (L*(x.main+1)^l)) ∧
      ∃R:Decider,∃r:Fin R.k,∃A e:ℕ,∀p:Listing,
        let P:=A*(p.source.length+1)^e
        ∃u,FileCall.Returns R r (Fields.word p.source) (Fields.word p.core.answer) u P ∧
          ∀x∈p.candidates,∀t,(alg x.entry.method).takes x.entry.input p.core.answer t (L*(x.main+1)^l)→u≤P*(t+1):=by
  obtain ⟨alg,methods,L,l,correct,R,r,H,h,race⟩:=raw_original
  obtain ⟨I,i,B,b,prepare⟩:=expanded
  let front:=fun n=>B*(n+1)^b
  let back:=fun n=>H*(n+front n+1)^h
  have fee:PolyBound (fun n=>front n+1+back n):=by
    dsimp only [front,back]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee
  refine ⟨alg,methods,L,l,correct,call I i R,Preparation.slot i r,A,e,?_⟩
  intro p
  let N:=p.source.length
  let F:=front N
  let Q:=H*((source p.candidates).length+1)^h
  let P:=A*(N+1)^e
  obtain ⟨s,hs,ready⟩:=prepare p
  obtain ⟨t,done,times⟩:=race p.core p.candidates p.candidates_nonempty
  have size_:(source p.candidates).length≤N+F:=
    (returned_length ready).trans (Nat.add_le_add_left hs _)
  have tail:Q≤back N:=Nat.mul_le_mul_left H (Nat.pow_le_pow_left (Nat.add_le_add_right size_ 1) h)
  have total:F+1+Q≤P:=(Nat.add_le_add_left tail (F+1)).trans (pay N)
  obtain ⟨u,hu,ret⟩:=FileCall.executed I i R r _ _ _ s t F Q ready done
  refine ⟨u,space_mono ret (show max F Q≤P by omega),?_⟩
  intro x hx v called
  have native:t≤Q*(v+1):=times x hx v called
  have prep:F+1≤(F+1)*(v+1):=Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have cost:u≤(F+1+Q)*(v+1):=by
    change u≤s+1+t at hu
    change s≤F at hs
    rw [Nat.add_mul]
    omega
  exact cost.trans (Nat.mul_le_mul_right _ total)

theorem generated (G:Decider) (o:Fin G.k):
    ∃alg:Fin 2→Routine,Nonempty (Methods alg) ∧ ∃L l:ℕ,
      (∀(c:Core) (x:Candidate c),∃t,(alg x.entry.method).takes x.entry.input c.answer t (L*(x.main+1)^l)) ∧
      ∃R:Decider,∃r:Fin R.k,∃A e:ℕ,∀(p:Listing) (raw:Input) (K W:ℕ),
        FileCall.Returns G o raw (Fields.word p.source) K W→
        let P:=A*(p.source.length+1)^e
        ∃u,FileCall.Returns R r raw (Fields.word p.core.answer) u (max W P) ∧
          ∀x∈p.candidates,∀t,(alg x.entry.method).takes x.entry.input p.core.answer t (L*(x.main+1)^l)→u≤K+1+P*(t+1):=by
  obtain ⟨alg,methods,L,l,correct,R,r,A,e,run⟩:=complete
  refine ⟨alg,methods,L,l,correct,call G o R,Preparation.slot o r,A,e,?_⟩
  intro p raw K W ready
  obtain ⟨t,done,compare⟩:=run p
  obtain ⟨u,hu,ret⟩:=FileCall.executed G o R r _ _ _ K t W (A*(p.source.length+1)^e) ready done
  refine ⟨u,ret,?_⟩
  intro x hx v called
  exact hu.trans (Nat.add_le_add_left (compare x hx v called) (K+1))

end Paper7.CircuitBlocks.Boundary.Deployment.Race
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Race.complete
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Race.generated

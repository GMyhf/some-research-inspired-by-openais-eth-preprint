import Paper7.CircuitBlocksRaceOriginal

/-! All race overhead is polynomial in the actual framed input file. The
candidate dimensions are recovered measures of the original owner records,
not extra cost advice. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment.Race
open SharedCircuit TruthCNF NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.RankReduction.Physical.GateQueries
open scoped BigOperators

theorem original_main (x:Partition):x.main≤3*(x.original.length+1)^2:=by
  have length_:x.original.length=x.b+1+x.S+(x.w+x.g)*CircuitEncoding.Code.width x.w x.g:=by
    simp only [Partition.original,Emit.bare,Source.sourceFile,List.length_append,
      ResidueSegments.unary_length,fields_length,Partition.S]
    omega
  have positive:0<CircuitEncoding.Code.width x.w x.g:=Nat.succ_pos _
  have count:x.w+x.g≤x.original.length:=by
    have:=Nat.le_mul_of_pos_right (x.w+x.g) positive
    omega
  have ports:Fintype.card (placement x.O x.P).Port≤x.w+x.g:=by
    rw [Fintype.card_sum]
    have left:=Fintype.card_subtype_le (fun i:Fin x.w=>(placement x.O x.P).exportInput i=true)
    have right:=Fintype.card_subtype_le (fun i:Fin x.g=>(placement x.O x.P).exportGate i=true)
    simpa only [Fintype.card_fin] using Nat.add_le_add left right
  have incidences:x.I≤(x.w+x.g)*x.b:=calc
    x.I=∑q:(placement x.O x.P).Port,(roster x.O x.P q).length:=rfl
    _≤∑_:(placement x.O x.P).Port,x.b:=by
      apply Finset.sum_le_sum;intro q _
      exact (List.length_filter_le ..).trans_eq List.length_finRange
    _=Fintype.card (placement x.O x.P).Port*x.b:=by simp
    _≤(x.w+x.g)*x.b:=Nat.mul_le_mul_right _ ports
  have block:x.b≤x.original.length:=x.labels.trans count
  have square:x.I≤x.original.length*x.original.length:=incidences.trans (Nat.mul_le_mul count block)
  have code:x.S≤x.original.length:=by omega
  change x.S+x.w+x.I≤3*(x.original.length+1)^2
  nlinarith only [square,code,count,Nat.zero_le x.g,Nat.zero_le x.original.length]

theorem source_media {c:Core} (xs:List (Candidate c)):
    source xs=Scratch.Map.media (fun x:Candidate c=>x.entry.file) xs:=by
  simp [source,Scratch.Map.media,Function.comp_def]

theorem size_polynomial {c:Core} (xs:List (Candidate c)):
    size xs≤(source xs).length+(source xs).length*(3*((source xs).length+1)^2):=by
  let N:=(source xs).length
  have base:=CircuitRace.MapFiles.media_inputs (fun x:Candidate c=>x.entry.file) xs
  rw [←source_media] at base
  have bound (x:Candidate c) (hx:x∈xs):x.main≤3*(N+1)^2:=by
    have raw:x.plan.partition.original.length≤x.entry.file.length:=by
      change x.plan.partition.original.length≤(Fields.unary x.entry.method.val++x.plan.partition.original).length
      rw [List.length_append];omega
    have small:x.plan.partition.original.length≤N:=raw.trans (base.2 x hx)
    exact (original_main x.plan.partition).trans (Nat.mul_le_mul_left 3
      (Nat.pow_le_pow_left (Nat.add_le_add_right small 1) 2))
  have sum: (xs.map Candidate.main).sum≤N*(3*(N+1)^2):=
    (CircuitRace.MapFiles.sum_bound xs Candidate.main _ bound).trans (Nat.mul_le_mul_right _ base.1)
  exact Nat.add_le_add_left sum N

theorem raw_original:
    ∃alg:Fin 2→Routine,Nonempty (Methods alg) ∧ ∃L l:ℕ,
      (∀(c:Core) (x:Candidate c),∃t,(alg x.entry.method).takes x.entry.input c.answer t (L*(x.main+1)^l)) ∧
      ∃R:Decider,∃r:Fin R.k,∃A e:ℕ,∀(c:Core) (xs:List (Candidate c)),xs≠[]→
        let P:=A*((source xs).length+1)^e
        ∃u,FileCall.Returns R r (Fields.word (source xs)) (Fields.word c.answer) u P ∧
          ∀x∈xs,∀t,(alg x.entry.method).takes x.entry.input c.answer t (L*(x.main+1)^l)→u≤P*(t+1):=by
  obtain ⟨alg,methods,L,l,correct,R,r,B,b,go⟩:=original
  have fee:PolyBound (fun n=>B*(n+n*(3*(n+1)^2)+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee
  refine ⟨alg,methods,L,l,correct,R,r,A,e,?_⟩
  intro c xs nonempty
  obtain ⟨u,ret,times⟩:=go c xs nonempty
  have cap:B*(size xs+1)^b≤A*((source xs).length+1)^e:=
    (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right (size_polynomial xs) 1) b)).trans (pay _)
  refine ⟨u,space_mono ret cap,?_⟩
  intro x hx t done
  exact (times x hx t done).trans (Nat.mul_le_mul_right _ cap)

end Paper7.CircuitBlocks.Boundary.Deployment.Race
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Race.raw_original

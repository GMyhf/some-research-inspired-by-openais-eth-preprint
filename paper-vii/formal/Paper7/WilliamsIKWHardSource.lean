import Paper7.WilliamsIKWProtocolInterface

/-! For arbitrarily distant source lengths a single total ordinary verifier
recognises a nonempty class of explicit tables, every member of which defeats
every requested polynomial circuit bound. -/
noncomputable section
namespace Paper7.WilliamsIKW
open WilliamsHierarchy WilliamsTableau WilliamsCertificate WilliamsLex CircuitLanguages CircuitLanguages.Preparation
open CountCompiler ReductionLanguages CircuitEncoding
theorem gate_fee (C:Circuit (Fin w)):C.gates≤2*(ExplicitFile.word C).length+1:=by
  change C.gates≤2*(CircuitLanguages.Fields.unary w++Code.write C).length+1
  rw [List.length_append,Code.size]
  have scale:1≤6+2*Code.width w C.gates:=by omega
  have he:=Nat.mul_le_mul_left C.gates scale
  rw [Nat.mul_one] at he;omega
theorem hard_inputs (G:ExactWidth.PolynomialCircuits):∃p:WilliamsHierarchy.Program,∃A:ℕ,∃pos:0<A,
    ∀K d N:ℕ,∃x:Word,N≤x.length ∧ p.acceptsWithin (CircuitLanguages.Fields.word x) (2^(A*(x.length+1))) ∧
      ∀C:Circuit (Fin (witnessWidth p A x.length)),witnessed p A pos x C→K*(x.length+1)^d<C.gates:=by
  obtain ⟨_,_,p,A,pos,_,hard⟩:=hard_histories G
  refine ⟨p,A,pos,?_⟩;intro K d N
  let F:=fun n:ℕ=>finiteBound (witnessWidth p A n)
  let B:=(Finset.range N).sup F
  by_contra! fails
  apply hard;refine ⟨B+K,d,?_⟩;intro x yes_
  by_cases low:x.length<N
  · obtain ⟨C,size_,valid⟩:=finite_witness p A pos x yes_
    have g:C.gates≤B:=(gate_fee C).trans (size_.trans (Finset.le_sup (f:=F) (Finset.mem_range.mpr low)))
    have u:0<(x.length+1)^d:=pow_pos (Nat.succ_pos _) _
    exact ⟨C,g.trans ((Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right _ u)),valid⟩
  · obtain ⟨C,v,le⟩:=fails x (by omega) yes_
    exact ⟨C,le.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)),v⟩
def sample (p:WilliamsHierarchy.Program) (A:ℕ) (pos:0<A) (x:Word)
    (f:Fin (2^(witnessWidth p A x.length))→Bool):Evidence p:=⟨base A pos x,f,[],[]⟩
theorem detectable (G:ExactWidth.PolynomialCircuits):∃p:WilliamsHierarchy.Program,∃A:ℕ,∃pos:0<A,
    ∃V:ReductionLanguages.Verifier,∀K d N:ℕ,∃x:Word,N≤x.length ∧
    (∃f,Accepts V.decider (CircuitLanguages.Fields.word (sample p A pos x f).file)) ∧
    ∀f,Accepts V.decider (CircuitLanguages.Fields.word (sample p A pos x f).file)→
      ∀C:Circuit (Fin (witnessWidth p A x.length)),C.eval=(sample p A pos x f).wire→K*(x.length+1)^d<C.gates:=by
  obtain ⟨p,A,pos,inputs⟩:=hard_inputs G;obtain ⟨V,law⟩:=Evidence.verifier p
  refine ⟨p,A,pos,V,?_⟩;intro K d N;obtain ⟨x,length_,accept,hard⟩:=inputs K d N
  let I:=base A pos x
  obtain ⟨_,complete_⟩:=WilliamsTableau.complete p (CircuitLanguages.Fields.word x) (A*(x.length+1))
  obtain ⟨S,valid⟩:=complete_.mpr accept
  let f:=fun i:Fin (2^(witnessWidth p A x.length))=>S (FiniteThreshold.digits _ i.val)
  have back:(sample p A pos x f).wire=S:=by
    funext y;apply congrArg S;apply FiniteThreshold.number_injective;exact FiniteThreshold.number_digits _ _ (FiniteThreshold.number_lt y)
  have ok:(sample p A pos x f).valid:=Eq.mpr (congrArg (fun Z:WilliamsTableau.Wire p I.h I.d=>
    Valid (CircuitLanguages.Fields.word x) (decodeTable I.time_room Z)) back) valid
  refine ⟨x,length_,⟨f,(law _).mpr ⟨rfl,ok⟩⟩,?_⟩;intro t yes C equal
  apply hard C
  exact Eq.mpr (congrArg (fun Z:WilliamsTableau.Wire p I.h I.d=>Valid (CircuitLanguages.Fields.word x) (decodeTable I.time_room Z)) equal)
    ((law _).mp yes).2
end Paper7.WilliamsIKW
#print axioms Paper7.WilliamsIKW.detectable

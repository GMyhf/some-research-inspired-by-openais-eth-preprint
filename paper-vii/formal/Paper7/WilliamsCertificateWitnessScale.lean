import Paper7.WilliamsCertificateScaledFee
import Paper7.WilliamsCircuitModel

noncomputable section
namespace Paper7.WilliamsCertificate
open WilliamsHierarchy WilliamsTableau CircuitLanguages CircuitLanguages.Preparation MainUniform
open ReductionLanguages CircuitEncoding Filter
def tableCircuit (w:ℕ) (f:(Fin w→Bool)→Bool):Circuit (Fin w):=fromTruth (TruthComposition.ofExpr (truthExpr w f))
theorem table_correct (w:ℕ) (f:(Fin w→Bool)→Bool):(tableCircuit w f).eval=f:=by
  funext x;exact ((fromTruth_exact _ x).2.trans (TruthComposition.ofExpr_eval _ x)).trans (truthExpr_eval w f x)
def finiteBound (w:ℕ):ℕ:=∑f:(Fin w→Bool)→Bool,(2*(ExplicitFile.word (tableCircuit w f)).length+1)
theorem finite_witness (p:WilliamsHierarchy.Program) (A:ℕ) (pos:0<A) (x:Word)
    (yes:p.acceptsWithin (CircuitLanguages.Fields.word x) (2^(A*(x.length+1)))):
    ∃C:Circuit (Fin (witnessWidth p A x.length)),2*(ExplicitFile.word C).length+1≤finiteBound (witnessWidth p A x.length) ∧
    witnessed p A pos x C:=by
  obtain ⟨fit,both⟩:=WilliamsTableau.complete p (CircuitLanguages.Fields.word x) (A*(x.length+1))
  obtain ⟨v,h⟩:=both.mpr yes;refine ⟨tableCircuit _ v,?_,?_⟩
  · exact Finset.single_le_sum (f:=fun f=>2*(ExplicitFile.word (tableCircuit (witnessWidth p A x.length) f)).length+1) (fun _ _=>Nat.zero_le _) (Finset.mem_univ v)
  · unfold witnessed;rw [table_correct];exact h

theorem budget (p:WilliamsHierarchy.Program) (A:ℕ):∃K d:ℕ,∀n:ℕ,∀C:Circuit (Fin (witnessWidth p A n)),
    2*(ExplicitFile.word C).length+1≤K*(n+C.gates+1)^d:=by
  let W:=witnessWidth p A
  let P:=fun z:ℕ=>2*((W z+1)+(z*(6+2*(W z+z+3))+4*(W z+z+3)+1))+1
  have poly:PolyBound P:=by
    unfold P W witnessWidth addrWidth
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul
  obtain ⟨K,d,h⟩:=poly;refine ⟨K,d,?_⟩;intro n C
  have le:W n≤W (n+C.gates):=by unfold W witnessWidth addrWidth;gcongr <;>omega
  apply le_trans _ (h (n+C.gates));unfold P
  have l1:=code_size _ C;have l2:C.gates≤n+C.gates:=Nat.le_add_left ..
  apply Nat.add_le_add_right (Nat.mul_le_mul_left 2 (l1.trans _)) 1
  gcongr

def SmallWitnesses (p:WilliamsHierarchy.Program) (A:ℕ) (pos:0<A):Prop:=
  ∀J:ℕ,0<J→∀ᶠn:ℕ in atTop,∀x:Word,x.length=n→p.acceptsWithin (CircuitLanguages.Fields.word x) (2^(A*(x.length+1)))→
    ∃C:Circuit (Fin (witnessWidth p A x.length)),C.gates≤2^(n/J) ∧ witnessed p A pos x C
theorem all_fees (p:WilliamsHierarchy.Program) (A:ℕ) (pos:0<A) (small:SmallWitnesses p A pos) (J:ℕ) (jp:0<J):
    ∃H:ℕ,∀x:Word,p.acceptsWithin (CircuitLanguages.Fields.word x) (2^(A*(x.length+1)))→
    ∃C:Circuit (Fin (witnessWidth p A x.length)),2*(ExplicitFile.word C).length+1≤2^(x.length/J+H) ∧ witnessed p A pos x C:=by
  obtain ⟨K,d,bytes⟩:=budget p A;obtain ⟨L,lp,fee⟩:=squeezed K d J jp
  obtain ⟨N,large⟩:=eventually_atTop.mp ((small L lp).and (fee 0 0))
  let F:=fun n:ℕ=>finiteBound (witnessWidth p A n);let H:=(Finset.range N).sup F
  refine ⟨H,?_⟩;intro x yes;let n:=x.length
  by_cases early:n<N
  · obtain ⟨C,cap,ok⟩:=finite_witness p A pos x yes
    have lim:F n≤H:=Finset.le_sup (f:=F) (Finset.mem_range.mpr early)
    exact ⟨C,cap.trans (lim.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_left ..)))),ok⟩
  · obtain ⟨easy,pay⟩:=large n (Nat.le_of_not_gt early)
    obtain ⟨C,cap,ok⟩:=easy x rfl yes
    have cost:=bytes n C
    have max_:K*(n+2^(n/L)+1)^d≤2^(n/J):=by simpa only [zero_add,add_zero] using pay
    have cash:=cost.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left cap n) 1) d))
    exact ⟨C,cash.trans (max_.trans (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_right ..))),ok⟩
end Paper7.WilliamsCertificate
#print axioms Paper7.WilliamsCertificate.all_fees

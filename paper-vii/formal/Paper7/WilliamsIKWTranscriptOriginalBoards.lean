import Paper7.WilliamsIKWTranscriptComparisonFiles
import Paper7.WilliamsIKWProtocolRegisters

/-! On its original packet the obstruction machine evaluates both C1s.
The genuine one is fixed before the challenge, with its whole code
charged to the board. Supplying its established correctness on actual
response addresses identifies the bad set at every round. -/
noncomputable section
namespace Paper7.WilliamsIKW.Transcript.Comparison
open WilliamsHierarchy NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open CircuitEncoding ReductionLanguages NativeValueOracle MainUniform MainUniform.Numbers MainUniform.SparseLogic SumCheck

def short (rs:Polynomial) (n Q:ℕ):ℕ:=Registers.height (rs.at_ n) Q+1
theorem short_file (rs:Polynomial):N (Request.source (rs:=rs)) (fun c=>short rs c.x.1 c.Q):=by
  let src:=Request.source (rs:=rs)
  have R:=Request.rounds_file (rs:=rs)
  have h:=plus (plus R Request.projections.2.2.1) (const src 1)
  exact plus (plus (mul R (plus (mul (const src 3) (plus h (const src 2))) (const src 1))) R) (const src 1)

theorem evaluator (rs:Polynomial):Test (Request.source (rs:=rs)) (flagged rs (short rs)):=by
  apply packet _ (short_file rs)
  · exact fun c=>Registers.short_room (rs.at_ c.x.1) c.Q
  · exact fun c=>Registers.challenge_room (rs.at_ c.x.1) c.Q ((Nat.zero_le c.round.val).trans_lt c.round.isLt)

theorem raw_boards (collapse:smallCircuits) (rs ms ts:Polynomial):
    ∃p:Polynomial,∀(S:Shape),S.rounds=rs→S.proofSize=ms→
      ∀(x:Input) (Q:ℕ),0<Q→∀(m:ProofBytes S x.1 Q) (T:Word),T.length≤ts.at_ (x.1+Q)→
        ∃B:Boards S x.1 Q,(∀i,(B i).gates≤p.at_ (x.1+Q)) ∧
          ∀i r z,let R:=S.rounds.at_ x.1;let M:=Registers.M R Q;let k:=R-(i.val+1)
            let pre:=previous i r
            (B i).eval (query i r z)=true↔suspect (Responses.answers (right (List.ofFn m)) R M k pre)
              (Responses.answers T R M k pre) (z.val:ℤ):=by
  obtain ⟨A,ne,reads⟩:=physical_language (evaluator rs)
  obtain ⟨p,make⟩:=auxiliary_boards collapse A (ne_nexp A ne) rs ms ts
  refine ⟨p,?_⟩;intro S R M x Q big m T fit
  obtain ⟨B,fee,correct⟩:=make S R M x Q m T fit
  subst rs
  refine ⟨B,fee,?_⟩
  intro i r z
  exact (correct i r z).trans (reads (Request.of_fields x Q big m T i r z))

theorem authentic {S:Shape} {n Q:ℕ} (J:CNFPad.Job) (fit:J.n≤S.rounds.at_ n)
    (bounded:J.n≤(CNFPad.raw J).length) (rows:J.m≤S.rounds.at_ n) (degree:(Compact.expr J).degree≤S.rounds.at_ n)
    (c:Word) (C:Circuit (Fin (Responses.arity (S.rounds.at_ n) (Registers.M (S.rounds.at_ n) Q))))
    (yes:∀a:Responses.Argument (S.rounds.at_ n) (Registers.M (S.rounds.at_ n) Q),
      C.eval a.pins=WordBits.digit (Registers.M (S.rounds.at_ n) Q) (total (Compact.expr J) a.pre a.k) a.b)
    (i:Fin (S.rounds.at_ n)) (r:Challenges S n Q) (z:Fin Q):
    let R:=S.rounds.at_ n;let M:=Registers.M R Q;let k:=R-(i.val+1);let pre:=previous i r
    suspect (Responses.answers c R M k pre) (Responses.answers (ExplicitFile.word C) R M k pre) (z.val:ℤ)↔
      z∈roots (Grid.scaled R (Compact.expr J)) (Responses.strategy c R M) i r:=by
  let R:=S.rounds.at_ n;let M:=Registers.M R Q;let k:=R-(i.val+1);let pre:=previous i r
  have size_:pre.length=i.val:=by simp [pre,previous]
  have when_:pre.length+1+k=R:=by
    rw [size_];unfold k R;omega
  have seen:∀a∈pre,Precision.Fits a (Registers.coordinate R Q):=Registers.segment _ _ ((List.ofFn r).take i.val)
  have exact_:=Registers.readings J R Q fit bounded rows C yes k pre when_ seen
  change suspect (Responses.answers c R M k pre) (Responses.answers (ExplicitFile.word C) R M k pre) _↔_
  rw [exact_]
  exact readings (Compact.expr J) degree (Responses.strategy c R M) k pre z _ rfl

theorem original_boards (collapse:smallCircuits) (rs ms ts:Polynomial):
    ∃p:Polynomial,∀(S:Shape),S.rounds=rs→S.proofSize=ms→
      ∀(x:Input) (Q:ℕ),0<Q→∀(m:ProofBytes S x.1 Q) (J:CNFPad.Job),
        let R:=S.rounds.at_ x.1;let M:=Registers.M R Q;let e:=Grid.scaled R (Compact.expr J)
        let a:=Responses.strategy (right (List.ofFn m)) R M
        J.n≤R→J.n≤(CNFPad.raw J).length→J.m≤R→(Compact.expr J).degree≤R→
        ∀C:Circuit (Fin (Responses.arity R M)),(ExplicitFile.word C).length≤ts.at_ (x.1+Q)→
          (∀b:Responses.Argument R M,C.eval b.pins=WordBits.digit M (total (Compact.expr J) b.pre b.k) b.b)→
          ∃B:Boards S x.1 Q,(∀i,(B i).gates≤p.at_ (x.1+Q)) ∧ (∀i r,forbidden B i r=roots e a i r) ∧
            (∀i r,(forbidden B i r).card≤R) ∧
            ∀v:ℤ,v≠total e [] R→∀r:Challenges S x.1 Q,check e a [] v (List.ofFn r)→∃i,r i∈forbidden B i r:=by
  obtain ⟨p,make⟩:=raw_boards collapse rs ms ts
  refine ⟨p,?_⟩;intro S R0 M0 x Q big m J
  dsimp only
  intro fit bounded rows degree C length_ yes
  let R:=S.rounds.at_ x.1;let M:=Registers.M R Q;let e:=Grid.scaled R (Compact.expr J)
  let a:=Responses.strategy (right (List.ofFn m)) R M
  obtain ⟨B,fee,correct⟩:=make S R0 M0 x Q big m (ExplicitFile.word C) length_
  have eq_ (i) (r:Challenges S x.1 Q):forbidden B i r=roots e a i r:=by
    ext z;simp only [forbidden,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (correct i r z).trans (authentic J fit bounded rows degree _ C yes i r z)
  refine ⟨B,fee,eq_,?_,?_⟩
  · intro i r;rw [eq_]
    apply badSize
    · simpa only [e,Grid.scaled,Expr.degree,Nat.zero_add] using degree
    · exact Grid.bounded _
  · intro v wrong r ok
    obtain ⟨i,h⟩:=reaches e a v r wrong ok
    exact ⟨i,(eq_ i r).symm ▸ h⟩

end Paper7.WilliamsIKW.Transcript.Comparison
#print axioms Paper7.WilliamsIKW.Transcript.Comparison.evaluator
#print axioms Paper7.WilliamsIKW.Transcript.Comparison.authentic
#print axioms Paper7.WilliamsIKW.Transcript.Comparison.original_boards

import Paper7.WilliamsIKWTranscriptOriginalBoards
import Paper7.WilliamsIKWTranscriptHonestBudget
import Paper7.WilliamsIKWProtocolCase

/-! Original Merlin and board quantifiers. The one yes-proof contains a
bounded real history C1 and one real answer C1 for all challenges. Every
no-proof, including malformed C1 files, gets a true polynomial-size
obstruction for its actual integer sum-check on the truncated history. -/
noncomputable section
namespace Paper7.WilliamsIKW.Transcript.ProtocolShape
open WilliamsHierarchy WilliamsTableau NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open CircuitEncoding ReductionLanguages NativeValueOracle MainUniform SumCheck Deployment

def sourceCase (x:Input) (Q:ℕ) (two:2≤Q) (m:Fin w→Bool):Case:=
  ⟨x,Q,(by omega),List.ofFn m⟩

def pass {L:Language} (P:Plan L) (a:Case) (r:List (Fin a.Q)):Prop:=
  let R:=Case.horizon P a
  let e:=Grid.scaled R (Compact.expr (Case.J P a))
  let strat:=Responses.strategy (Case.code a) R (Registers.M R a.Q)
  check e strat [] 0 r

theorem file_budget (h t:Polynomial):∃p:Polynomial,∀n Q,
    2*h.at_ n+2*t.at_ (n+Q)+2≤p.at_ (n+Q):=by
  have hp:PolyBound h.at_:=⟨_,_,fun _=>le_rfl⟩
  have tp:PolyBound t.at_:=⟨_,_,fun _=>le_rfl⟩
  have both:PolyBound (fun u=>2*h.at_ u+2*t.at_ u+2):=
    PolyBound.add (PolyBound.add (PolyBound.mul (PolyBound.constant _) hp) (PolyBound.mul (PolyBound.constant _) tp))
      (PolyBound.constant _)
  obtain ⟨c,d,cost⟩:=both
  refine ⟨⟨c,d⟩,?_⟩;intro n Q
  apply le_trans _ (cost (n+Q))
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (mono h (Nat.le_add_right _ _))) _) _

theorem truthful (J:CNFPad.Job) (R Q:ℕ) (fit:J.n≤R) (bounded:J.n≤(CNFPad.raw J).length) (rows:J.m≤R)
    (degree:(Compact.expr J).degree≤R) (C:Circuit (Fin (Responses.arity R (Registers.M R Q))))
    (yes:∀b:Responses.Argument R (Registers.M R Q),C.eval b.pins=WordBits.digit (Registers.M R Q)
      (total (Compact.expr J) b.pre b.k) b.b)
    (zero:total (Compact.expr J) [] R=0) (zs:List (Fin Q)) (len:zs.length=R):
    check (Grid.scaled R (Compact.expr J)) (Responses.strategy (ExplicitFile.word C) R (Registers.M R Q)) [] 0 zs:=by
  let e:=Grid.scaled R (Compact.expr J)
  let a:=Responses.strategy (ExplicitFile.word C) R (Registers.M R Q)
  let allowed:=fun z:ℤ=>Precision.Fits z (Registers.coordinate R Q)
  have actual (k:ℕ) (pre:List ℤ) (time:pre.length+1+k=R) (seen:∀u∈pre,allowed u):
      a k pre=honest e k pre:=by
    have grid:=Registers.readings J R Q fit bounded rows C yes k pre time seen
    exact (congrArg Grid.interpolant grid).trans (Grid.readings_exact R (Compact.expr J) degree k pre)
  have accepts:=Stages.faithful e a allowed actual (Registers.coordinate_ R Q) [] zs (by simp [len]) (by simp)
  have claim:total e [] zs.length=0:=by rw [len,Grid.scaled_total,zero,mul_zero]
  rw [claim] at accepts
  exact accepts

theorem implemented {L:Language} (collapse:smallCircuits) (P:Plan L):
    ∃S:Shape,S.rounds=P.rounds ∧ S.rootBound=P.rounds ∧
      (∀x:Input,L x→∀(Q:ℕ) (two:2≤Q),∃m:ProofBytes S x.1 Q,
        ∀r:Challenges S x.1 Q,pass P (sourceCase x Q two m) (List.ofFn r)) ∧
      (∀x:Input,¬L x→∀(Q:ℕ) (two:2≤Q),∀m:ProofBytes S x.1 Q,∃B:Boards S x.1 Q,
        (∀i,(B i).gates≤S.boardSize.at_ (x.1+Q)) ∧ (∀i r,(forbidden B i r).card≤S.rootBound.at_ x.1) ∧
        ∀r:Challenges S x.1 Q,pass P (sourceCase x Q two m) (List.ofFn r)→∃i,r i∈forbidden B i r):=by
  obtain ⟨ts,truth⟩:=TruthBudget.supplied collapse P.rounds
  obtain ⟨ms,capacity⟩:=file_budget P.historySize ts
  obtain ⟨bs,make⟩:=Comparison.original_boards collapse P.rounds ms ts
  let S:Shape:=⟨P.rounds,ms,P.rounds,bs⟩
  refine ⟨S,rfl,rfl,?_,?_⟩
  · intro x lx Q two
    let R:=P.rounds.at_ x.1;let M:=Registers.M R Q
    obtain ⟨hist,hlen,valid⟩:=P.complete x lx
    let I:=Deployment.table P.a P.d x hist
    let J:=Compact.job P.form I
    obtain ⟨bounded,small,rows,deg,zero⟩:=P.bounded x hist hlen
    obtain ⟨C,size_,true_⟩:=truth x.1 Q J bounded small
    have pack:weight hist (ExplicitFile.word C)≤ms.at_ (x.1+Q):=
      (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 hlen) (Nat.mul_le_mul_left 2 size_)) _).trans (capacity x.1 Q)
    obtain ⟨m,_,first,second⟩:=proof_bytes (ms.at_ (x.1+Q)) hist (ExplicitFile.word C) pack
    let a:=sourceCase x Q two m
    have hcode:Case.hist P a=hist:=by
      change (left (List.ofFn m)).take (P.historySize.at_ x.1)=hist
      rw [first,List.take_of_length_le hlen]
    have same:Case.J P a=J:=by
      change Compact.job P.form (Deployment.table P.a P.d x (Case.hist P a))=_
      rw [hcode]
    refine ⟨m,?_⟩
    intro r
    change check (Grid.scaled R (Compact.expr (Case.J P a))) (Responses.strategy (right (List.ofFn m)) R M) [] 0 (List.ofFn r)
    rw [same,second]
    exact truthful J R Q (bounded.trans small) bounded rows deg C true_ (zero.mpr valid) _ List.length_ofFn
  · intro x no Q two m
    let c:=sourceCase x Q two m;let J:=Case.J P c;let R:=P.rounds.at_ x.1
    obtain ⟨bounded,small,rows,degree,_⟩:=Case.limits P c
    obtain ⟨C,len,yes⟩:=truth x.1 Q J bounded small
    obtain ⟨B,price,_,sparse,hit⟩:=make S rfl rfl x Q c.positive m J (bounded.trans small) bounded rows degree C len yes
    refine ⟨B,price,sparse,?_⟩;intro r ok
    exact hit 0 (Case.wrong P c no) r ok

end Paper7.WilliamsIKW.Transcript.ProtocolShape
#print axioms Paper7.WilliamsIKW.Transcript.ProtocolShape.truthful
#print axioms Paper7.WilliamsIKW.Transcript.ProtocolShape.implemented

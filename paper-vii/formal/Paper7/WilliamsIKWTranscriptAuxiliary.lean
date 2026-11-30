import Paper7.WilliamsIKWTranscriptRoots
import Paper7.WilliamsIKWProtocolExponential

/-! A proof comparison can use the honest response circuit as an
additional fixed file. Its actual bit length is paid, and it is never
part of the varying challenge. -/
noncomputable section
namespace Paper7.WilliamsIKW.Transcript
open WilliamsHierarchy NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitEncoding ReductionLanguages
open MainUniform MainUniform.Numbers MainUniform.SparseLogic SumCheck

theorem physical_language {α:Type} {s:α→Word} {P:α→Prop} (reads:Test s P):
    ∃A:Language,NE A ∧ ∀x,A (Fields.word (s x))↔P x:=by
  have raw:Computes (Exponential.padded s (fun _=>0)) s:=(copy _).computes.second
  exact Exponential.by_table (const s 0) (fun _=>Nat.zero_le _) (raw.then_ reads)

theorem small_heads (collapse:smallCircuits) (A:Language) (cert:NEXP A) (limit_:ℕ→ℕ) (rate:PolyBound limit_):
    ∃p:Polynomial,∀(n:ℕ) (H:Word) (w:ℕ),H.length+w≤limit_ n→
      ∃C:Circuit (Fin w),C.gates≤p.at_ n ∧ ∀y:Fin w→Bool,C.eval y=true↔A (Fields.word (H++List.ofFn y)):=by
  obtain ⟨P,boards⟩:=small_prefix collapse A cert
  have poly:PolyBound (fun n=>P.at_ (limit_ n)):=
    PolyBound.mul (PolyBound.constant _) (PolyBound.pow (PolyBound.add rate (PolyBound.constant _)) _)
  obtain ⟨K,e,fee⟩:=poly
  refine ⟨⟨K,e⟩,?_⟩;intro n H w fit
  obtain ⟨C,cost,value⟩:=boards H w
  exact ⟨C,cost.trans ((mono P fit).trans (fee n)),value⟩

def with_aux (T:Word) (x:Input) (Q:ℕ) (m:Word) (i:ℕ) (w:Word):Word:=
  Files.pair T (input x Q m i w)

theorem contextual_aux (T:Word) (x:Input) (Q:ℕ) (m:Word) (i:ℕ) (w:Word):
    with_aux T x Q m i []++w=with_aux T x Q m i w:=by
  change Files.pair T (context x Q m i)++w=Files.pair T (input x Q m i w)
  rw [←contextual _ _ _ _ w];simp [Files.pair,Relativized.Counter.Tagged.pairWord,List.append_assoc]

theorem auxiliary_boards (collapse:smallCircuits) (A:Language) (cert:NEXP A) (rs ms ts:Polynomial):
    ∃p:Polynomial,∀(S:Shape),S.rounds=rs→S.proofSize=ms→
      ∀(x:Input) (Q:ℕ) (m:ProofBytes S x.1 Q) (T:Word),T.length≤ts.at_ (x.1+Q)→
        ∃B:Boards S x.1 Q,(∀i,(B i).gates≤p.at_ (x.1+Q)) ∧
          ∀i r z,(B i).eval (query i r z)=true↔A (Fields.word (with_aux T x Q (List.ofFn m) i.val (history i r z))):=by
  let cap:=fun n=>2*ts.at_ n+1+limit rs ms n
  have auxfee:PolyBound ts.at_:=⟨_,_,fun _=>le_rfl⟩
  have poly:PolyBound cap:=PolyBound.add (PolyBound.add (PolyBound.mul (PolyBound.constant _) auxfee)
    (PolyBound.constant _)) (limit_poly ..)
  obtain ⟨p,small⟩:=small_heads collapse A cert cap poly
  refine ⟨p,?_⟩;intro S R M x Q m T tc
  let H:=fun i:Fin (S.rounds.at_ x.1)=>with_aux T x Q (List.ofFn m) i.val []
  have enough (i:Fin (S.rounds.at_ x.1)):(H i).length+span i.val Q≤cap (x.1+Q):=by
    have fit:=fits x Q m i
    change (Files.pair T (context x Q (List.ofFn m) i.val)).length+_≤_
    rw [NativeDfsLeaf.Product.pair_size]
    unfold cap
    rw [←R,←M]
    omega
  choose B cost eval_ using fun i=>small (x.1+Q) (H i) (span i.val Q) (enough i)
  refine ⟨B,cost,?_⟩;intro i r z
  have sem:=eval_ i (query i r z)
  rwa [query_bytes,show H i=with_aux T x Q (List.ofFn m) i.val [] from rfl,contextual_aux] at sem

theorem board_sound {S:Shape} {n Q:ℕ} (B:Boards S n Q) (e:Expr) (a:Strategy)
    (actual:∀i r z,(B i).eval (query i r z)=true↔z∈roots e a i r)
    (deg:e.degree≤S.rootBound.at_ n)
    (cost:∀(i:Fin (S.rounds.at_ n)) (r:Challenges S n Q),
      (a (S.rounds.at_ n-(i.val+1)) (previous i r)).natDegree≤S.rootBound.at_ n):
    (∀i r,forbidden B i r=roots e a i r) ∧ (∀i r,(forbidden B i r).card≤S.rootBound.at_ n) ∧
      ∀c:ℤ,c≠total e [] (S.rounds.at_ n)→∀r:Challenges S n Q,check e a [] c (List.ofFn r)→∃i,r i∈forbidden B i r:=by
  have eq_ (i) (r:Challenges S n Q):forbidden B i r=roots e a i r:=by
    ext z;simp only [forbidden,Finset.mem_filter,Finset.mem_univ,true_and];exact actual i r z
  refine ⟨eq_,?_,?_⟩
  · intro i r;rw [eq_];exact badSize _ _ _ _ _ _ deg (cost i r)
  · intro c wrong r ok
    obtain ⟨i,hit⟩:=reaches e a c r wrong ok
    exact ⟨i,(eq_ i r).symm ▸ hit⟩

end Paper7.WilliamsIKW.Transcript
#print axioms Paper7.WilliamsIKW.Transcript.physical_language
#print axioms Paper7.WilliamsIKW.Transcript.auxiliary_boards
#print axioms Paper7.WilliamsIKW.Transcript.board_sound

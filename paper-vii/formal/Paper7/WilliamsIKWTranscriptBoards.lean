import Paper7.WilliamsIKWTranscriptBytes
import Paper7.WilliamsIKWAdvice

/-! Restrict the actual circuit for one NEXP bit language to a self-delimited
protocol context. One polynomial works for all contexts, including empty
first-round prefixes, and for every choice of field size. -/
noncomputable section
namespace Paper7.WilliamsIKW.Transcript
open WilliamsHierarchy NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitEncoding ReductionLanguages

theorem small_prefix (collapse:smallCircuits) (A:Language) (cert:NEXP A):
    ∃p:Polynomial,∀(H:Word) (w:ℕ),∃C:Circuit (Fin w),C.gates≤p.at_ (H.length+w) ∧
      ∀y:Fin w→Bool,C.eval y=true↔A (Fields.word (H++List.ofFn y)):=by
  obtain ⟨a,d,small⟩:=collapse A cert
  have poly:PolyBound (fun t:ℕ=>t+a*(t+1)^d):=
    PolyBound.add PolyBound.identity (PolyBound.mul (PolyBound.constant _)
      (PolyBound.pow (PolyBound.add PolyBound.identity (PolyBound.constant _)) _))
  obtain ⟨K,e,price⟩:=poly
  refine ⟨⟨K,e⟩,?_⟩
  intro H w
  obtain ⟨D,fee,correct⟩:=small (H.length+w)
  let C:=CircuitWilliams.restrictInstance H.get D
  have use_:=CircuitWilliams.restricted H.get D
  refine ⟨C,?_,?_⟩
  · rw [show C.gates=H.length+D.gates from use_.1]
    exact (Nat.add_le_add (Nat.le_add_right _ _) fee).trans (price _)
  · intro y
    rw [Universal.fixed_word H y,show C.eval y=D.eval (Fin.append H.get y) from use_.2 y]
    exact correct _

def limit (r m:Polynomial) (N:ℕ):ℕ:=
  2*N+2*N+2*m.at_ N+2*r.at_ N+4+r.at_ N*(N+1)

theorem mono (p:Polynomial) {m n:ℕ} (h:m≤n):p.at_ m≤p.at_ n:=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h _) _)

theorem limit_poly (r m:Polynomial):PolyBound (limit r m):=by
  have R:PolyBound r.at_:=⟨_,_,fun _=>le_rfl⟩
  have M:PolyBound m.at_:=⟨_,_,fun _=>le_rfl⟩
  unfold limit
  repeat' first|exact R|exact M|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul

theorem fits {S:Shape} (x:Input) (Q:ℕ) (m:ProofBytes S x.1 Q) (i:Fin (S.rounds.at_ x.1)):
    (context x Q (List.ofFn m) i.val).length+span i.val Q≤limit S.rounds S.proofSize (x.1+Q):=by
  let t:=x.1+Q
  have round:i.val+1≤S.rounds.at_ t:=i.isLt.trans_le (mono _ (Nat.le_add_right _ _))
  have width:bits Q≤t+1:=Nat.add_le_add_right ((Nat.log2_le_self _).trans (Nat.le_add_left _ _)) _
  have cells:span i.val Q≤S.rounds.at_ t*(t+1):=Nat.mul_le_mul round width
  simp only [context,input,NativeDfsLeaf.Product.pair_size,Fields.bits,List.length_ofFn,tally,
    List.length_replicate,List.length_nil,Nat.add_zero,limit]
  change _≤2*t+2*t+2*S.proofSize.at_ t+2*S.rounds.at_ t+4+S.rounds.at_ t*(t+1)
  have hn:x.1≤t:=Nat.le_add_right _ _
  have hq:Q≤t:=Nat.le_add_left _ _
  have param:S.proofSize.at_ (x.1+Q)=S.proofSize.at_ t:=rfl
  omega

theorem small_boards (collapse:smallCircuits) (A:Language) (cert:NEXP A) (rsize msize:Polynomial):
    ∃p:Polynomial,∀(S:Shape),S.rounds=rsize→S.proofSize=msize→
      ∀(x:Input) (Q:ℕ) (m:ProofBytes S x.1 Q),∃B:Boards S x.1 Q,
        (∀i,(B i).gates≤p.at_ (x.1+Q)) ∧
        ∀i r z,(B i).eval (query i r z)=true↔
          A (Fields.word (input x Q (List.ofFn m) i.val (history i r z))):=by
  obtain ⟨P,small⟩:=small_prefix collapse A cert
  have poly:PolyBound (fun n=>P.at_ (limit rsize msize n)):=
    PolyBound.mul (PolyBound.constant _) (PolyBound.pow (PolyBound.add (limit_poly _ _) (PolyBound.constant _)) _)
  obtain ⟨K,e,fee⟩:=poly
  refine ⟨⟨K,e⟩,?_⟩
  intro S R M x Q m
  let H:=fun i:Fin (S.rounds.at_ x.1)=>context x Q (List.ofFn m) i.val
  choose B cost eval_ using fun i:Fin (S.rounds.at_ x.1)=>small (H i) (span i.val Q)
  refine ⟨B,?_,?_⟩
  · intro i
    have fit:=fits x Q m i
    have rate:=fee (x.1+Q)
    rw [←R,←M] at rate
    exact (cost i).trans ((mono P fit).trans rate)
  · intro i r z
    have sem:=eval_ i (query i r z)
    rwa [query_bytes,show H i=context x Q (List.ofFn m) i.val from rfl,contextual] at sem

end Paper7.WilliamsIKW.Transcript
#print axioms Paper7.WilliamsIKW.Transcript.small_prefix
#print axioms Paper7.WilliamsIKW.Transcript.small_boards

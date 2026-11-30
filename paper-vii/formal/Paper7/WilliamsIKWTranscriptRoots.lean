import Paper7.WilliamsIKWTranscriptBoards
import Paper7.WilliamsIKWProtocolObstruction

/-! The board cut out of the true bit language accepts exactly the roots
on one transcript prefix. A successful false integer claim must use one
of those roots on its own chronological verifier challenges. -/
noncomputable section
namespace Paper7.WilliamsIKW.Transcript
open WilliamsHierarchy CircuitLanguages CircuitEncoding ReductionLanguages SumCheck

def previous {S:Shape} {n Q:ℕ} (i:Fin (S.rounds.at_ n)) (r:Challenges S n Q):List ℤ:=
  ((List.ofFn r).take i.val).map (fun z=>(z.val:ℤ))

def roots {S:Shape} {n Q:ℕ} (e:Expr) (a:Strategy) (i:Fin (S.rounds.at_ n)) (r:Challenges S n Q):Finset (Fin Q):=
  bad Q e a (S.rounds.at_ n-(i.val+1)) (previous i r)

theorem reaches {S:Shape} {n Q:ℕ} (e:Expr) (a:Strategy) (c:ℤ) (r:Challenges S n Q)
    (false_:c≠total e [] (S.rounds.at_ n)) (accept:check e a [] c (List.ofFn r)):
    ∃i:Fin (S.rounds.at_ n),r i∈roots e a i r:=by
  have err:c≠total e [] (List.ofFn r).length:=by simpa only [List.length_ofFn] using false_
  obtain ⟨j,hit⟩:=at_prefix e a [] (List.ofFn r) (forced e a [] c _ err accept)
  let i:Fin (S.rounds.at_ n):=⟨j.val,by simpa only [List.length_ofFn] using j.isLt⟩
  exact ⟨i,by simpa only [roots,previous,List.getElem_ofFn,List.length_ofFn,List.nil_append,i] using hit⟩

theorem root_boards (collapse:smallCircuits) (A:Language) (cert:NEXP A) (rs ms:Polynomial):
    ∃p:Polynomial,∀(S:Shape),S.rounds=rs→S.proofSize=ms→
      ∀(x:Input) (Q:ℕ) (m:ProofBytes S x.1 Q) (e:Expr) (a:Strategy),
      (∀(i:Fin (S.rounds.at_ x.1)) (r:Challenges S x.1 Q) (z:Fin Q),A (Fields.word (input x Q (List.ofFn m) i.val (history i r z)))↔z∈roots e a i r)→
      e.degree≤S.rootBound.at_ x.1→
      (∀(i:Fin (S.rounds.at_ x.1)) (r:Challenges S x.1 Q),(a (S.rounds.at_ x.1-(i.val+1)) (previous i r)).natDegree≤S.rootBound.at_ x.1)→
      ∃B:Boards S x.1 Q,(∀i,(B i).gates≤p.at_ (x.1+Q)) ∧
        (∀i r,forbidden B i r=roots e a i r) ∧
        (∀i r,(forbidden B i r).card≤S.rootBound.at_ x.1) ∧
        ∀c:ℤ,c≠total e [] (S.rounds.at_ x.1)→∀r:Challenges S x.1 Q,
          check e a [] c (List.ofFn r)→∃i,r i∈forbidden B i r:=by
  obtain ⟨p,make⟩:=small_boards collapse A cert rs ms
  refine ⟨p,?_⟩
  intro S R M x Q m e a enc deg poly
  obtain ⟨B,price,val⟩:=make S R M x Q m
  have eq_ (i) (r:Challenges S x.1 Q):forbidden B i r=roots e a i r:=by
    ext z
    simp only [forbidden,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (val i r z).trans (enc i r z)
  refine ⟨B,price,eq_,?_,?_⟩
  · intro i r;rw [eq_]
    exact badSize _ _ _ _ _ _ deg (poly i r)
  · intro c wrong r hit
    obtain ⟨i,err⟩:=reaches e a c r wrong hit
    exact ⟨i,(eq_ i r).symm ▸ err⟩

end Paper7.WilliamsIKW.Transcript
#print axioms Paper7.WilliamsIKW.Transcript.reaches
#print axioms Paper7.WilliamsIKW.Transcript.root_boards

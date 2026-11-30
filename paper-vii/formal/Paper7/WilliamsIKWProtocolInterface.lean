import Paper7.WilliamsLexLowerBound

/-! Integer challenges are encoded with the same most-significant-first source
fields as raw C1. One round's obstruction reads exactly the preceding challenges
and one proposed value. This interface supports perfect-completeness algebraic
verification and reconstruction from a hard truth table. -/
noncomputable section
namespace Paper7.WilliamsIKW
open WilliamsHierarchy NativeDfsControl.Files CircuitLanguages ReductionLanguages CircuitEncoding
abbrev Word:=List Bool
def EXP (L:Language):Prop:=∃a d:ℕ,∃D:Decider,DecidesWithin D L (fun n=>2^(a*(n+1)^d))
def smallCircuits:Prop:=∀L:Language,NEXP L→Ppoly L
structure Polynomial where
  coefficient:ℕ
  degree:ℕ
def Polynomial.at_ (p:Polynomial) (n:ℕ):ℕ:=p.coefficient*(n+1)^p.degree
structure Shape where
  rounds:Polynomial
  proofSize:Polynomial
  rootBound:Polynomial
  boardSize:Polynomial
def bits (Q:ℕ):ℕ:=Q.log2+1
def span (i Q:ℕ):ℕ:=(i+1)*bits Q
abbrev Challenges (S:Shape) (n Q:ℕ):=Fin (S.rounds.at_ n)→Fin Q
abbrev ProofBytes (S:Shape) (n Q:ℕ):=Fin (S.proofSize.at_ (n+Q))→Bool
def challengeFile {S:Shape} {n Q:ℕ} (r:Challenges S n Q):Word:=
  (List.ofFn (fun i=>Code.field (bits Q) (r i).val)).flatten
def file (S:Shape) (x:Input) (Q:ℕ) (m:ProofBytes S x.1 Q) (r:Challenges S x.1 Q):Word:=
  NativeDfsControl.Files.pair (Fields.bits x) (NativeDfsControl.Files.pair (tally Q)
    (NativeDfsControl.Files.pair (List.ofFn m) (challengeFile r)))
def accepted (S:Shape) (V:ReductionLanguages.Verifier) (x:Input) (Q:ℕ) (m:ProofBytes S x.1 Q)
    (r:Challenges S x.1 Q):Prop:=Accepts V.decider (Fields.word (file S x Q m r))
def query {S:Shape} {n Q:ℕ} (i:Fin (S.rounds.at_ n)) (r:Challenges S n Q) (z:Fin Q)
    (j:Fin (span i.val Q)):Bool:=
  let row:=j.val/bits Q
  let col:Fin (bits Q):=⟨j.val%bits Q,Nat.mod_lt _ (Nat.succ_pos _)⟩
  if h:row < i.val then FiniteThreshold.digits (bits Q) (r ⟨row,h.trans i.isLt⟩).val col
  else FiniteThreshold.digits (bits Q) z.val col
abbrev Boards (S:Shape) (n Q:ℕ):=(i:Fin (S.rounds.at_ n))→Circuit (Fin (span i.val Q))
def forbidden {S:Shape} {n Q:ℕ} (B:Boards S n Q) (i:Fin (S.rounds.at_ n))
    (r:Challenges S n Q):Finset (Fin Q):=Finset.univ.filter (fun z=>(B i).eval (query i r z))
structure Protocol (L:Language) where
  shape:Shape
  verifier:ReductionLanguages.Verifier
  complete:∀x:Input,L x→∀Q:ℕ,2≤Q→∃m:ProofBytes shape x.1 Q,
    ∀r:Challenges shape x.1 Q,accepted shape verifier x Q m r
  reject:∀x:Input,¬L x→∀Q:ℕ,2≤Q→∀m:ProofBytes shape x.1 Q,∃B:Boards shape x.1 Q,
    (∀i,(B i).gates≤shape.boardSize.at_ (x.1+Q)) ∧
    (∀i r,(forbidden B i r).card≤shape.rootBound.at_ x.1) ∧
    (∀r,accepted shape verifier x Q m r→∃i,r i∈forbidden B i r)
theorem query_local {S:Shape} {n Q:ℕ} (i:Fin (S.rounds.at_ n)) {r t:Challenges S n Q}
    (agree:∀j:Fin (S.rounds.at_ n),(j.val < i.val) → r j = t j) (z:Fin Q):
    query i r z=query i t z:=by
  funext j;unfold query;dsimp only;split
  · rename_i h;rw [agree _ h]
  · rfl
theorem forbidden_local {S:Shape} {n Q:ℕ} (B:Boards S n Q) (i:Fin (S.rounds.at_ n)) {r t:Challenges S n Q}
    (agree:∀j:Fin (S.rounds.at_ n),(j.val < i.val) → r j = t j):forbidden B i r=forbidden B i t:=by
  ext z;simp only [forbidden,Finset.mem_filter,Finset.mem_univ,true_and,query_local i agree z]
end Paper7.WilliamsIKW
#print axioms Paper7.WilliamsIKW.forbidden_local

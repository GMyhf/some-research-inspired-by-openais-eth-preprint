import Paper7.WilliamsCertificateController

noncomputable section
namespace Paper7.WilliamsCertificate
open WilliamsHierarchy WilliamsTableau CircuitLanguages CircuitLanguages.Preparation MainUniform
open ReductionLanguages CircuitEncoding
def witnessWidth (p:WilliamsHierarchy.Program) (A n:ℕ):ℕ:=addrWidth p (A*(n+1)+1) (A*(n+1)+2)
def base (A:ℕ) (pos:0<A) (x:Word):Instance:=Batch.instance_ A pos (fun _=>[]) ⟨x,[]⟩
def witnessed (p:WilliamsHierarchy.Program) (A:ℕ) (pos:0<A) (x:Word) (C:Circuit (Fin (witnessWidth p A x.length))):Prop:=
  Valid (CircuitLanguages.Fields.word x) (decodeTable (base A pos x).time_room C.eval)
def PolyWitnesses (p:WilliamsHierarchy.Program) (A:ℕ) (pos:0<A):Prop:=
  ∃K d:ℕ,∀x:Word,p.acceptsWithin (CircuitLanguages.Fields.word x) (2^(A*(x.length+1)))→
    ∃C:Circuit (Fin (witnessWidth p A x.length)),C.gates≤K*(x.length+1)^d ∧ witnessed p A pos x C
theorem code_size (w:ℕ) (C:Circuit (Fin w)):
    (ExplicitFile.word C).length≤(w+1)+(C.gates*(6+2*(w+C.gates+3))+4*(w+C.gates+3)+1):=by
  change (CircuitLanguages.Fields.unary w++Code.write C).length≤_
  rw [List.length_append,Code.size]
  have len:(CircuitLanguages.Fields.unary w).length=w+1:=by simp [CircuitLanguages.Fields.unary]
  have wid:Code.width w C.gates≤w+C.gates+3:=by unfold Code.width;have:=Nat.log2_le_self (w+C.gates+2);omega
  rw [len];gcongr
theorem bounds (p:WilliamsHierarchy.Program) (A K d:ℕ):∃M b:ℕ,∀(n:ℕ)(C:Circuit (Fin (witnessWidth p A n))),
    C.gates≤K*(n+1)^d→2*(ExplicitFile.word C).length+1≤M*(n+1)^b:=by
  let W:=witnessWidth p A;let G:=fun n:ℕ=>K*(n+1)^d
  let P:=fun n:ℕ=>2*((W n+1)+(G n*(6+2*(W n+G n+3))+4*(W n+G n+3)+1))+1
  have bill:PolyBound P:=by
    unfold P W witnessWidth addrWidth G
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨M,b,pay⟩:=bill;refine ⟨M,b,?_⟩;intro n C cap;apply le_trans _ (pay n)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 ((code_size _ C).trans (by unfold P G W at *;gcongr))) 1
theorem same_language (p:WilliamsHierarchy.Program) (A:ℕ) (pos:0<A) (L:Language)
    (correct:∀x:Word,p.acceptsWithin (CircuitLanguages.Fields.word x) (2^(A*(x.length+1)))↔L (CircuitLanguages.Fields.word x))
    (f:Word→Word) (law:∀a b,f (NativeDfsControl.Files.pair a b)=a) (S:ℕ→ℕ)
    (small:∀x:Word,L (CircuitLanguages.Fields.word x)→∃C:Circuit (Fin (witnessWidth p A x.length)),
      2*(ExplicitFile.word C).length+1≤S x.length ∧ witnessed p A pos x C):
    language p A pos f S=L:=by
  funext inp;let x:=CircuitLanguages.Fields.bits inp
  have len:x.length=inp.1:=List.length_ofFn
  have original:CircuitLanguages.Fields.word x=inp:=CircuitLanguages.Fields.word_bits inp
  apply propext;constructor
  · rintro ⟨v,ok⟩;let q:Batch:=⟨x,List.ofFn v⟩;let I:=q.instance_ A pos f
    have run_:p.acceptsWithin (CircuitLanguages.Fields.word x) I.T:=(WilliamsTableau.exact p _ I.d I.T I.area).mp ⟨I.history p,ok⟩
    exact original ▸ (correct x).mp run_
  · intro good;obtain ⟨C,fit,yes⟩:=small x (original ▸ good)
    obtain ⟨v,hit⟩:=packet f (ExplicitFile.word C) law (S inp.1) (len ▸ fit)
    refine ⟨v,?_⟩
    change Valid (CircuitLanguages.Fields.word x) (decodeTable (base A pos x).time_room (Evaluator.tape (f (List.ofFn v)) p (base A pos x).h (base A pos x).d))
    rw [hit,Evaluator.listed p (base A pos x).h (base A pos x).d C];exact yes
end Paper7.WilliamsCertificate
#print axioms Paper7.WilliamsCertificate.same_language

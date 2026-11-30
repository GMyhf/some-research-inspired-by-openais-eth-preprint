import Paper7.WilliamsTableauLocalVerifier

/-! The ordinary compiler passes through the canonical listed representation and
strips the unary width field on real tapes to produce the original raw C1 bytes. -/
namespace Paper7.WilliamsTableau
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CircuitLanguages.Preparation.CountCompiler CircuitEncoding
theorem raw_compiler (V:Verifier):∃P:Decider,∃o:Fin P.k,∃A d:ℕ,∀(x:Input)(w:ℕ),
    let C:=ExactWidth.instance_ V x w
    Decoder.At P o (ExactWidth.request x w) (Fields.word (Code.write C)) (A*(x.1+w+2)^d) ∧
      (Code.write C).length≤A*(x.1+w+2)^d:=by
  obtain ⟨D,o,K,e,put⟩:=ExactWidth.compiled V
  refine ⟨call D o ListedHeader.strip,slot o ListedHeader.stripped,4*K+6,e,?_⟩
  intro x w;let C:=ExactWidth.instance_ V x w;let page:=ExactWidth.namedFile V x w
  have data_:page=Fields.word (CircuitLanguages.Fields.unary w++Code.write C):=rfl
  have first:= (put x w).1;have size_:= (put x w).2
  have second:Decoder.At ListedHeader.strip ListedHeader.stripped page (Fields.word (Code.write C)) (3*page.1+5):=
    ListedHeader.tail_file w (Code.write C)
  obtain ⟨t,ht,stop⟩:=Decoder.thenAt first second
  have pos:1≤(x.1+w+2)^e:=Nat.one_le_pow _ _ (by omega)
  have fit:K*(x.1+w+2)^e+1+(3*page.1+5)≤(4*K+6)*(x.1+w+2)^e:=by
    change page.1≤K*(x.1+w+2)^e at size_;nlinarith only [size_,pos]
  have raw:(Code.write C).length≤page.1:=by rw [data_];change _≤(CircuitLanguages.Fields.unary w++Code.write C).length;rw [List.length_append];exact Nat.le_add_left .. 
  exact ⟨⟨t,ht.trans fit,stop⟩,(raw.trans size_).trans (Nat.mul_le_mul_right _ (by omega))⟩

theorem original (p:WilliamsHierarchy.Program):∃V:Verifier,∃P:Decider,∃o:Fin P.k,∃A e:ℕ,∀I:Instance,
    let z:=Fields.word I.source;let w:=I.h+I.d;let C:=ExactWidth.instance_ V z w
    Decoder.At P o (ExactWidth.request z w) (Fields.word (Code.write C)) (A*(z.1+w+2)^e) ∧
    (Code.write C).length≤A*(z.1+w+2)^e ∧
      ((¬∃y:Fin w→Bool,C.eval y=true)↔Valid (Fields.word I.x) (I.history p)):=by
  obtain ⟨V,file⟩:=local_verifier p;obtain ⟨P,o,A,e,compile⟩:=raw_compiler V
  refine ⟨V,P,o,A,e,?_⟩;intro I;dsimp only;let x:=Fields.word I.source;let w:=I.h+I.d
  have val (y:Fin w→Bool):(ExactWidth.instance_ V x w).eval y=true ↔ ¬Location.good p (I.atAddress y):=(ExactWidth.truth ..).trans (file I y)
  have all_:=I.all_addresses p
  refine ⟨(compile x w).1,(compile x w).2,?_⟩
  rw [not_exists];apply Iff.trans _ all_;exact forall_congr' (fun y=>(not_congr (val y)).trans not_not)
end Paper7.WilliamsTableau
#print axioms Paper7.WilliamsTableau.original

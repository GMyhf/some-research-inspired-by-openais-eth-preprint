import Paper7.CircuitLanguageExactWidthCNFPrinter
import Paper7.CircuitLanguageExactWidthEquivalence

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
open CircuitEncoding SharedCircuit DefinitionalCNF WordSimulation.MultiTape ReductionLanguages

theorem original_file:∃M : Decider,∃o : Fin M.k,∃K d : ℕ,∀{w : ℕ} (c : Circuit (Fin w)),
    let x:=Fields.word (Code.write c);let y:=Fields.word (written c)
    Decoder.At M o x y (K*(x.1+w+2)^d) ∧ y.1≤K*(x.1+w+2)^d:=by
  obtain ⟨D,i,a,e,run_⟩:=listed_printer
  let F:=fun z : ℕ=>z+(100*(z+1)^2+1+a*(z+1)^e)
  have poly:PolyBound F:=by
    let I:=PolyBound.identity
    let one:=PolyBound.constant 1
    let base:=I.add one
    exact I.add ((((PolyBound.constant 100).mul (base.pow 2)).add one).add ((PolyBound.constant a).mul (base.pow e)))
  obtain ⟨K,d,ub⟩:=poly
  refine ⟨call Listings.machine Listings.out D,Preparation.slot Listings.out i,K,d,?_⟩;intro w c
  let x:=Fields.word (Code.write c);let z:=x.1+w+1
  have sz:(source c).length+1=z+1:=by simp only [source,ExplicitFile.word,Fields.unary,List.length_append,List.length_replicate,
    List.length_singleton,z,x,Fields.word];omega
  have raw:=Listings.listed c;have staged:=run_ c;rw [sz] at staged
  have full:=Decoder.thenAt raw staged
  have direct:Decoder.At (call Listings.machine Listings.out D) (Preparation.slot Listings.out i) x (Fields.word (written c)) (100*(z+1)^2+1+a*(z+1)^e):=full
  have size_:=Decoder.size direct
  have len:x.1≤z:=by unfold z;omega
  have bound:=ub z
  obtain ⟨t,ht,ok⟩:=direct
  refine ⟨⟨t,?_,ok⟩,?_⟩
  · exact (ht.trans (Nat.le_add_left _ z)).trans bound
  · exact (size_.trans (Nat.add_le_add_right len _)).trans bound

end Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.original_file


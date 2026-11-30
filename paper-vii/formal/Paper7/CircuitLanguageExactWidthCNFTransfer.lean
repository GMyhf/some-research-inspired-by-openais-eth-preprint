import Paper7.CircuitLanguageExactWidthCNFOriginal

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
open CircuitEncoding SharedCircuit DefinitionalCNF WordSimulation.MultiTape ReductionLanguages

def original (c : Circuit (Fin w)):IndexedCNF.Instance:=⟨w,c.gates,CircuitEncoding.formula c⟩
def sat (q : IndexedCNF.Instance):Prop:=∃z,Holds q.2.2 z
noncomputable def paths (q : IndexedCNF.Instance):ℕ:=Nat.card {z // Holds q.2.2 z}
def variableCount (q : IndexedCNF.Instance):=q.1+q.2.1
def fixedDensity (q : IndexedCNF.Instance):Prop:=q.2.2.length≤4*variableCount q+1 ∧ ∀C∈q.2.2,C.length≤3

theorem original_contract (c : Circuit (Fin w)):
    IndexedCNF.file.parse (written c)=some (original c,[]) ∧ variableCount (original c)=w+c.gates ∧
    (original c).2.2.length≤4*c.gates+1 ∧ fixedDensity (original c) ∧
    paths (original c)=Nat.card {x : Fin w→Bool // c.eval x=true} ∧ (sat (original c)↔∃x,c.eval x=true):=by
  obtain ⟨_,length_,short⟩:=formula_size c
  refine ⟨BitStream.Codec.parse_bits ..,rfl,length_,⟨?_,short⟩,Nat.card_congr (CircuitEncoding.solutionEquiv c),?_⟩
  · change (CircuitEncoding.formula c).length≤4*(w+c.gates)+1;omega
  · constructor
    · rintro ⟨z,h⟩;let x:=CircuitEncoding.solutionEquiv c ⟨z,h⟩;exact ⟨x.val,x.property⟩
    · rintro ⟨x,h⟩;let z:=(CircuitEncoding.solutionEquiv c).symm ⟨x,h⟩;exact ⟨z.val,z.property⟩

theorem fixed_call (D : Decider) (clock : ℕ→ℕ)
    (solver:∀q,fixedDensity q→ExactWidth.Decision D (Fields.word (IndexedCNF.file.bits q)) (sat q) (clock (variableCount q))):
    ∃M : Decider,∃K d : ℕ,∀{w : ℕ} (c : Circuit (Fin w)),let x:=Fields.word (Code.write c)
      ExactWidth.Decision M x (∃y,c.eval y=true) (K*(x.1+w+2)^d+1+clock (w+c.gates)):=by
  obtain ⟨P,o,K,d,print⟩:=original_file
  refine ⟨call P o D,K,d,?_⟩;intro w c
  have spec:=original_contract c
  have next:=solver (original c) spec.2.2.2.1
  exact ExactWidth.through (print c).1 next spec.2.2.2.2.2

end Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.original_contract
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.fixed_call


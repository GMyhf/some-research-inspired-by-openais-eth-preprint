import Paper7.WilliamsLexPrepare
import Paper7.WilliamsLexSelected
import Paper7.CircuitOraclePhysicalCall

noncomputable section
namespace Paper7.WilliamsLex
open WilliamsHierarchy WilliamsTableau WilliamsCertificate NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape
def language (p:WilliamsHierarchy.Program) (a:ℕ) (O:Word→Bool) (x:Input):Prop:=
  let raw:=CircuitLanguages.Fields.bits x
  choice O (InputFile.index p a raw) (InputFile.sheet p a raw)=true
theorem physical (p:WilliamsHierarchy.Program) (a:ℕ) (O:Word→Bool)
    (np:ReductionLanguages.NP (fun x=>O (List.ofFn x.2)=true)):EwithNP (language p a O):=by
  obtain ⟨D,o,K,e,generate⟩:=InputFile.generate p a
  obtain ⟨H,fee⟩:=InputFile.fee p a K e
  let M:=Relativized.Handoff.call D o machine
  refine ⟨O,np,_,_,H,M,?_⟩;intro x
  let w:=CircuitLanguages.Fields.bits x
  let dest:=InputFile.source p a w;let i:=InputFile.index p a w;let head:=InputFile.sheet p a w
  let bill:=K*(InputFile.charge p a w+1)^e
  obtain ⟨t,ht,ready⟩:=generate w
  have front:FileCall.Returns D o x (CircuitLanguages.Fields.word dest) t bill:=by
    change FileCall.Returns D o (CircuitLanguages.Fields.word w) _ _ _ at ready
    exact (CircuitLanguages.Fields.word_bits x) ▸ ready
  let u:=2*head.length+1+2*(i+1)
  obtain ⟨stop,answer⟩:=original O head i
  obtain ⟨v,hv,halt,eq_⟩:=Relativized.Handoff.called D o machine O x (CircuitLanguages.Fields.word dest) t u
    front.1 front.2.1 front.2.2.1 stop
  have size_:dest.length≤w.length+t:=returned_length ready
  have family:u≤2*dest.length+1:=by
    change 2*head.length+1+2*(i+1)≤2*(prepared head i).length+1
    simp only [prepared,List.length_append,encode_size,List.length_cons,List.length_replicate];omega
  have h:t≤bill:=ht
  have bound:=fee w
  have len:w.length=x.1:=List.length_ofFn
  rw [Nat.mul_assoc 3 K] at bound
  change 3*bill+2*w.length+3≤2^(H*(w.length+1)) at bound
  rw [len] at bound
  refine ⟨v,?_,halt,?_⟩
  · have total:v≤3*bill+2*w.length+3:=by omega
    rw [len] at total;exact total.trans bound
  · exact (congrArg (fun b:Bool=>b=true) (eq_.trans answer)).to_iff
theorem on_bits (p:WilliamsHierarchy.Program) (a:ℕ) (pos:0<a) (O:Word→Bool) (x:Word)
    (y:Fin (witnessWidth p a x.length)→Bool):
    language p a O ⟨_,Fin.append x.get y⟩ ↔ selector p O (base a pos x) y=true:=by
  let z:=x++List.ofFn y
  have raw:CircuitLanguages.Fields.bits ⟨_,Fin.append x.get y⟩=z:=by
    change List.ofFn (Fin.append x.get y)=x++List.ofFn y;rw [List.ofFn_fin_append,List.ofFn_get]
  obtain ⟨left_,right_⟩:=InputFile.on_instance p a x y
  have same:InputFile.index p a z=FiniteThreshold.number y:=by
    unfold InputFile.index
    rw [←CountCompiler.Sharp.digits_value,InputFile.word,show InputFile.addr p a z=List.ofFn y from right_,CountCompiler.Sharp.digits_value]
  have head:InputFile.sheet p a z=header (capacity p (base a pos x)) (base a pos x).exponent x:=by
    unfold InputFile.sheet InputFile.width
    rw [show InputFile.original p a z=x from left_];rfl
  unfold language;rw [raw];dsimp only;rw [same,head];rfl
end Paper7.WilliamsLex
#print axioms Paper7.WilliamsLex.physical
#print axioms Paper7.WilliamsLex.on_bits

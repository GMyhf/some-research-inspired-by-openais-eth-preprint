import Paper7.CircuitLanguageExactWidthEnumeratePad
import Paper7.CircuitLanguageExplicitVerifier
import Paper7.CircuitOracleWitnessAddressRead
import Paper7.CircuitOracleCompactWorkspace
import Paper7.NativeBinaryMemory

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
open Relativized WordSimulation.MultiTape ReductionLanguages CircuitEncoding.Code FiniteThreshold
open Counter ResidueHeaders

def query (z : Word) (w j : ℕ):=Tagged.pairWord z (field w j)
def questions (z : Word) (w : ℕ):=(List.range (2^w)).map (query z w)
def source (w : ℕ) (z : Word):=Tagged.pairWord (buffer w) z
def envelope (w : ℕ):=Fields.unary (2^w)++buffer w
def response (q : Word):=FamilyDecision.answer (ExplicitFile.verifierProgram true) (Fields.word q)

theorem covered (c : CircuitEncoding.Circuit (Fin w)):
    ((questions (ExplicitFile.word c) w).any response=true) ↔∃y,c.eval y=true:=by
  rw [List.any_eq_true]
  have test (j : ℕ):response (query (ExplicitFile.word c) w j)=true↔c.eval (digits w j)=true:=by
    unfold response query field
    rw [ShortWitness.pair_data,←ExplicitFile.observed];exact ExplicitFile.exact c _
  constructor
  · rintro ⟨q,hi,ok⟩
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hi
    exact ⟨digits w j,(test j).mp ok⟩
  · rintro ⟨y,yes⟩
    let j:=number y
    have small:j<2^w:=number_lt y
    have eq:digits w j=y:=number_injective w (number_digits w j small)
    exact ⟨_,List.mem_map.mpr ⟨j,List.mem_range.mpr small,rfl⟩,(test j).mpr (eq.symm ▸ yes)⟩

theorem pointwise:∃K b : ℕ,∀q : Word,∃t≤K*(q.length+1)^b,
    let D:=ExplicitFile.checker true;let s:=run D.machine (D.initial (Fields.word q)) t
    D.stopped s ∧ s.register D.accept=response q:=by
  obtain ⟨K,b,clock⟩:=ExplicitFile.clock true
  refine ⟨K,b,?_⟩;intro q
  obtain ⟨t,ht,ok,iff_⟩:=clock (Fields.word q)
  exact ⟨t,ht,ok,Bool.eq_iff_iff.mpr iff_⟩

theorem source_parts (w : ℕ) (z : Word):source w z=envelope w++z:=by
  simp only [source,envelope,Tagged.pairWord,buffer,List.length_replicate,List.append_assoc]
theorem prefix_size (w : ℕ):(envelope w).length=2*(2^w)+1:=by
  simp only [envelope,Fields.unary,buffer,List.length_append,List.length_replicate,List.length_singleton];omega
theorem source_heads (w : ℕ) (tail : Word):let z:=Fields.unary w++tail;let raw:=NativeBinary.memory (source w z)
    Header raw 0 (2^w) ∧ Header raw (2*2^w+1) w:=by
  let z:=Fields.unary w++tail
  constructor
  · have first:=WitnessShape.header_key [] (buffer w++z) (2^w)
    simpa only [source_parts,envelope,List.append_assoc,List.nil_append,List.length_nil] using first
  · rw [←prefix_size,source_parts];exact WitnessShape.header_key (envelope w) tail w

def pairMachine:=PairMedia.pack device port_
def pairPort:Fin pairMachine.k:=PairMedia.port device port_

theorem source_file (w : ℕ) (tail : Word):let z:=Fields.unary w++tail;let x:=Fields.word z;let E:=2^w
    Decoder.At pairMachine pairPort x (Fields.word (source w z)) (3*x.1+5+1+30*(E+w+2)^2+1+(5*E+2*x.1+6)):=by
  let z:=Fields.unary w++tail
  let x:=Fields.word z
  have prev:=Decoder.packed (printed w tail)
  simp only [Fields.bits_word] at prev
  have len:(Fields.word (buffer w)).1=2^w:=List.length_replicate
  rw [PairMedia.fee,len] at prev
  exact prev

end Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust.covered
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust.source_file


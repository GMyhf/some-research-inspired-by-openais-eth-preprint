import Paper7.WilliamsIKWTranscriptBytes
import Paper7.WilliamsCertificateMedia

/-! A fixed proof vector packs two variable-size C1 files and trailing
padding. The projections are total ordinary polynomial-time programs on
all bit strings, including arbitrary dishonest prover messages. -/
noncomputable section
namespace Paper7.WilliamsIKW.Transcript
open NativeDfsControl NativeDfsControl.Files CircuitLanguages ReductionLanguages MainUniform MainUniform.Numbers

theorem tail_reader:∃f:Word→Word,Computes (id:Word→Word) f ∧ ∀a b,f (Files.pair a b)=b:=by
  obtain ⟨D,o,F,A,e,run_,law⟩:=snd_ (Prod.fst:Word×Word→Word) Prod.snd
  let f:=fun w:Word=>Fields.bits (F (Fields.word w))
  have print_:Prints (id:Word→Word) f:=⟨D,o,F,A,e,run_,fun w=>(Fields.word_bits _).symm⟩
  refine ⟨f,print_.computes,?_⟩
  intro a b
  have h:=law (a,b)
  change F (Fields.word (Files.pair a b))=Fields.word b at h
  exact (congrArg Fields.bits h).trans (Fields.bits_word b)

def left (w:Word):Word:=WilliamsCertificate.read_guess.choose w
def tail (w:Word):Word:=tail_reader.choose w
def right (w:Word):Word:=left (tail w)

theorem left_file:Computes (id:Word→Word) left:=WilliamsCertificate.read_guess.choose_spec.1
theorem tail_file:Computes (id:Word→Word) tail:=tail_reader.choose_spec.1
theorem right_file:Computes (id:Word→Word) right:=tail_file.then_ (left_file.reindex tail)

theorem left_pair (a b:Word):left (Files.pair a b)=a:=WilliamsCertificate.read_guess.choose_spec.2 _ _
theorem tail_pair (a b:Word):tail (Files.pair a b)=b:=tail_reader.choose_spec.2 _ _

def weight (a b:Word):ℕ:=2*a.length+2*b.length+2
def packed (N:ℕ) (a b:Word):Word:=Files.pair a (Files.pair b (List.replicate (N-weight a b) false))

theorem packed_length (N:ℕ) (a b:Word) (fit:weight a b≤N):(packed N a b).length=N:=by
  simp only [packed,weight,NativeDfsLeaf.Product.pair_size,List.length_replicate]
  unfold weight at fit
  omega

theorem views (N:ℕ) (a b:Word):left (packed N a b)=a ∧ right (packed N a b)=b:=by
  exact ⟨left_pair ..,by rw [right,packed,tail_pair,left_pair]⟩

theorem proof_bytes (N:ℕ) (a b:Word) (fit:weight a b≤N):
    ∃m:Fin N→Bool,List.ofFn m=packed N a b ∧ left (List.ofFn m)=a ∧ right (List.ofFn m)=b:=by
  let out:=packed N a b
  have len:out.length=N:=packed_length _ _ _ fit
  let m:=fun i:Fin N=>out.get (i.cast len.symm)
  have exact_:List.ofFn m=out:=by
    apply List.ext_getElem (by rw [List.length_ofFn,len])
    intro i hi _
    rw [List.getElem_ofFn]
    rfl
  exact ⟨m,exact_,exact_ ▸ (views N a b)⟩

theorem packed_file {α:Type} {s a b:α→Word} {N:α→ℕ}
    (size_:MainUniform.Numbers.N s N) (first_:Computes s a) (second_:Computes s b):
    Computes s (fun x=>packed (N x) (a x) (b x)):=by
  have l:MainUniform.Numbers.N s (fun x=>(a x).length):=(NativeValueOracle.Capped.totalize first_).length_.computes
  have r:MainUniform.Numbers.N s (fun x=>(b x).length):=(NativeValueOracle.Capped.totalize second_).length_.computes
  have cost:MainUniform.Numbers.N s (fun x=>weight (a x) (b x)):=
    plus (plus (mul (const s 2) l) (mul (const s 2) r)) (const s 2)
  have room:=minus size_ cost
  have zero:Computes s (fun x=>List.replicate (N x-weight (a x) (b x)) false):=by
    apply (room.then_ (substitute _ (fun _=>[false])).computes).congr
    intro x
    rw [←List.map_eq_flatMap,List.map_const']
    simp only [tally,List.length_replicate]
  exact first_.both (second_.both zero)

end Paper7.WilliamsIKW.Transcript
#print axioms Paper7.WilliamsIKW.Transcript.right_file
#print axioms Paper7.WilliamsIKW.Transcript.proof_bytes
#print axioms Paper7.WilliamsIKW.Transcript.packed_file

import Paper7.NormalBarrierTracePhysicalChoice
import Paper7.NormalBarrierSparseBudgetSource
import Paper7.NativeDfsLeafProductLoop
/-! Naming the input arity from the naked topological gate encoding costs
polynomial time in the true arity and file length, even with unused inputs. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Bare
open NativeDfsControl NativeDfsControl.Files CircuitEncoding
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages FiniteControl
open QuadraticVerifier.RankReduction.Physical.GateQueries
open CountCompiler

theorem prepare {α:Type} (w:α→ℕ) (C:(x:α)→Circuit (Fin (w x))) (param:α→Word):
    ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀x,
      let c:=Code.write (C x);let n:=w x+c.length+(param x).length
      let P:=A*(n+1)^e
      ∃t≤P,FileCall.Returns D o (Fields.word (Files.pair c (param x)))
        (Fields.word (Files.pair (ExplicitFile.word (C x)) (param x))) t P:=by
  let code:=fun x=>Code.write (C x);let name:=fun x=>ExplicitFile.word (C x)
  let src:=fun x=>Files.pair (code x) (param x)
  have post:= (fst_ name src).both ((snd_ name src).then_ (snd_ code param))
  obtain ⟨D,o,B,b,go⟩:=callback (fst_ code param) post Listings.machine Listings.out
  have fee:PolyBound (fun n=>B*(4*(n+1)+1)^b+100*(n+2)^2):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,cd⟩:=fee;refine ⟨D,o,A,e,?_⟩;intro x
  let k:=w x;let n:=k+(code x).length+(param x).length
  obtain ⟨t,ht,stop,home,contents⟩:=SparseBudget.name_file (C x) []
  simp only [List.append_nil] at stop home contents ht
  have run_:=FileCall.from_clock Listings.machine Listings.out (Fields.word (code x)) (Fields.word (name x))
    t ⟨stop,home,contents⟩
  obtain ⟨u,hu,done_⟩:=go x t t run_
  have he:t≤100*(n+2)^2:=by
    change t≤100*((code x).length+k+2)^2 at ht
    apply ht.trans;apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;dsimp only [n];omega
  have room:(src x).length+(name x).length+1≤4*(n+1)+1:=by
    simp only [src,name,ExplicitFile.word,NativeDfsLeaf.Product.pair_size,List.length_append,ResidueSegments.unary_length]
    dsimp only [n,k,code];omega
  have paid:B*((src x).length+(name x).length+1)^b+t≤A*(n+1)^e:=
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room _)) he).trans (cd n)
  exact ⟨u,hu.trans paid,space_mono done_ paid⟩

theorem solve {α:Type} (w:α→ℕ) (C:(x:α)→Circuit (Fin (w x))) (param out:α→Word) (f:α→ℕ)
    (pos:∀x,0<f x) (backend:TraceClock.Runs (fun x=>Files.pair (ExplicitFile.word (C x)) (param x)) out f):
    ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀x,
      let c:=Code.write (C x);let n:=w x+c.length+(param x).length
      let P:=A*(n+1)^e
      ∃t≤f x*P,FileCall.Returns D o (Fields.word (Files.pair c (param x))) (Fields.word (out x)) t P:=by
  obtain ⟨D,o,A,a,first⟩:=prepare w C param
  obtain ⟨E,e,B,b,last⟩:=backend
  have fee:PolyBound (fun n=>A*(n+1)^a+1+B*(4*(n+1)+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨G,g,bill⟩:=fee;refine ⟨call D o E,Preparation.slot o e,G,g,?_⟩;intro x
  let c:=Code.write (C x);let n:=w x+c.length+(param x).length
  let mid:=Files.pair (ExplicitFile.word (C x)) (param x)
  let P:=A*(n+1)^a;let Q:=B*(mid.length+1)^b
  obtain ⟨t,ht,one⟩:=first x;obtain ⟨u,hu,two⟩:=last x
  obtain ⟨v,hv,done_⟩:=FileCall.executed D o E e _ _ _ t u P Q one two
  have len:mid.length≤4*(n+1):=by
    simp only [mid,ExplicitFile.word,NativeDfsLeaf.Product.pair_size,List.length_append,ResidueSegments.unary_length]
    dsimp only [n,c];omega
  have cost:P+1+Q≤G*(n+1)^g:=(Nat.add_le_add_left (Nat.mul_le_mul_left B
    (Nat.pow_le_pow_left (Nat.succ_le_succ len) b)) _).trans (bill n)
  have clock:v≤f x*(G*(n+1)^g):=calc
    v≤t+1+u:=hv
    _≤f x*(P+1)+f x*Q:=Nat.add_le_add ((Nat.succ_le_succ ht).trans (Nat.le_mul_of_pos_left _ (pos x))) hu
    _≤f x*(G*(n+1)^g):=by rw [←Nat.mul_add];exact Nat.mul_le_mul_left _ cost
  exact ⟨v,clock,space_mono done_ (show max P Q≤G*(n+1)^g by omega)⟩
end Paper7.NormalBarrier.BinaryModulus.Physical.Bare
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Bare.prepare
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Bare.solve


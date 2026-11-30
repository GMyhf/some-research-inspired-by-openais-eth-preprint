import Paper7.NativeFamilyClosedCount
import Paper7.NativeArithmeticOracleCanonical

/-! The actual original public file is handed from the query printer
to the canonical count-bit controller. One fixed oracle machine returns
the full natural count file, with a clock charged to that public file. -/
namespace Paper7.NativeFamilyClosedQuery
open NativeBoolean NativeBinary WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages

theorem canonical_file (F:Family h) (hk:h≤123) (n z:Term h)
    (O:Input→ℕ) (sharp:SharpP O) (canonicalCount:CountCompiler.IsCount O):
    ∃C e m q k:ℕ,∃M:Relativized.Machine q k,∃out:Fin k,∃A d:ℕ,
      ∀(v:Fin h→ℕ) (pre:List Bool),∃t≤A*((ParameterStream.binarySource hk v pre).1+1)^d,
        let S:=M.execute (CountBits.oracle O) 0 (M.initial (ParameterStream.binarySource hk v pre)) t
        M.command S=.halt ∧ S.head out=0 ∧
        ∀j b,S.tape out j b=RawWriter.sourceCell (Fields.word (CircuitEncoding.Code.field
          (((BinaryCode.query (closed F n z C e v pre)).1+2)^m+1)
          (Nat.card {x:Fin (n.eval v)→Bool//
            rows 0 (NativeBinary.memory (pre++List.ofFn x)) (F.rows v) (z.eval v)=true}))) j b:=by
  obtain ⟨C,e,meaning⟩:=canonical F O canonicalCount
  obtain ⟨D,o,prep,A₀,d₀,printed,query⟩:=binary_printed F hk n z C e
  obtain ⟨m,A₁,d₁,counted⟩:=CountBits.ordinary_file O sharp
  let P:=fun x=>A₀*(x+1)^d₀
  let Q:=fun x=>x+P x
  let clock_:=fun x=>P x+1+A₁*(Q x+1)^d₁
  have polynomial:PolyBound clock_:=by
    unfold clock_ P Q
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨A,d,bound⟩:=polynomial
  let R:=CountBits.device m
  let M:=Relativized.Handoff.call D o R
  let out:=Preparation.slot o (Fin.last (Counter.Streams.T 13))
  refine ⟨C,e,m,_,_,M,out,A,d,?_⟩
  intro v pre
  let x:=ParameterStream.binarySource hk v pre
  let y:=BinaryCode.query (closed F n z C e v pre)
  have image:prep x=y:=query v pre
  obtain ⟨a,ha,stop,head,cells⟩:=printed x
  rw [image] at cells
  obtain ⟨b,hb,halt,position,bytes⟩:=counted y
  obtain ⟨t,ht,stopped,view⟩:=Relativized.Handoff.captured D o R (CountBits.oracle O) x y a b
    stop head cells halt
  have size:y.1≤Q x.1:=by
    rw [←image]
    exact Decoder.size (printed x)
  have second:b≤A₁*(Q x.1+1)^d₁:=hb.trans
    (Nat.mul_le_mul_left A₁ (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) d₁))
  have first_:a≤P x.1:=ha
  have total:t≤clock_ x.1:=by
    change t≤P x.1+1+A₁*(Q x.1+1)^d₁
    omega
  simp only [CountBits.file] at bytes
  rw [meaning n z v pre] at bytes
  refine ⟨t,total.trans (bound x.1),stopped,?_,?_⟩
  · exact (view (Fin.last (Counter.Streams.T 13))).1.trans position
  intro j b
  exact (congrArg (fun c=>c j b) (view (Fin.last (Counter.Streams.T 13))).2).trans (bytes j b)

#print axioms canonical_file
end Paper7.NativeFamilyClosedQuery

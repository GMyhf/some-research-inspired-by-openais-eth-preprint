import Paper7.NativeArithmeticBinaryPrinter
import Paper7.NativeArithmeticCanonicalCount
import Paper7.CountingBitHome
import Paper7.CircuitOraclePhysicalCapture

/-! One genuine original-source oracle computation prints the entire
closed query, hands its actual output tape to the count-bit controller,
and returns the complete canonical integer weight sum. -/
namespace Paper7.NativeArithmeticFile.Threshold.Query
open FinitePrecision ReductionLanguages NativeBoolean CircuitLanguages CircuitLanguages.Preparation
open CircuitLanguages.Relativized
open WordSimulation WordSimulation.MultiTape
open scoped BigOperators

theorem canonical_file (f : Input→ℕ) (sharp : SharpP f) (canonical : CountCompiler.IsCount f) :
    ∃c e m q k : ℕ,
    ∃M : Relativized.Machine q k,∃out : Fin k,∃A d : ℕ,
    ∀(w n : ℕ) (ps : List (Instruction w)) (N : ℕ),
      n+w≤N → ps.length≤N → Valid (Evaluation.base (n+w)) ps →
      ∀g : (Fin n→Bool)→FinitePrecision.Word w,(∀x y,value w n ps x y=g x) →
        ∃t≤A*(N+1)^d,
          let S:=M.execute (CountBits.oracle f) 0
            (M.initial (QueryStream.binarySource (values w n ps.length N) (publicFile w n ps))) t
          M.command S=.halt ∧ S.head out=0 ∧
          ∀z b,S.tape out z b=RawWriter.sourceCell
            (Fields.word (CircuitEncoding.Code.field
              (((BinaryCode.query (closedDescription c e w n ps N)).1+2)^m+1)
              (∑x,(g x).val))) z b:=by
  obtain ⟨c,e,semantics⟩:=canonical_weighted f canonical
  obtain ⟨D,port_,prep,A₀,d₀,printer,meaning⟩:=binary_printed c e
  obtain ⟨m,A₁,d₁,counted⟩:=CountBits.ordinary_file f sharp
  obtain ⟨L,h,length_⟩:=standard_query_length c e
  let sourceSize (N : ℕ):=2254*(N+1)^2
  let querySize (N : ℕ):=L*(N+1)^h
  let clock_ (N : ℕ):=A₀*(sourceSize N+1)^d₀+1+A₁*(querySize N+1)^d₁
  have polynomial : PolyBound clock_:=by
    unfold clock_ sourceSize querySize
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨A,d,bound⟩:=polynomial
  let R:=CountBits.device m
  let M:=Relativized.Handoff.call D port_ R
  let out:=Preparation.slot port_ (Fin.last (Counter.Streams.T 13))
  refine ⟨c,e,m,_,_,M,out,A,d,?_⟩
  intro w n ps N hn hg legal g means
  let x:=QueryStream.binarySource (values w n ps.length N) (publicFile w n ps)
  let y:=BinaryCode.query (closedDescription c e w n ps N)
  have image : prep x=y:=meaning w n ps N
  obtain ⟨v,hv,stop,head,cells⟩:=printer x
  rw [image] at cells
  obtain ⟨u,hu,halt,position,bytes⟩:=counted y
  obtain ⟨t,ht,stopped,view⟩:=Relativized.Handoff.captured D port_ R (CountBits.oracle f) x y v u
    stop head cells halt
  have inputSmall : x.1≤sourceSize N:=binary_source_length w n ps N hn hg
  have querySmall : y.1≤querySize N:=length_ w n ps N hn hg
  have first : v≤A₀*(sourceSize N+1)^d₀:=hv.trans
    (Nat.mul_le_mul_left A₀ (Nat.pow_le_pow_left (Nat.add_le_add_right inputSmall 1) d₀))
  have second : u≤A₁*(querySize N+1)^d₁:=hu.trans
    (Nat.mul_le_mul_left A₁ (Nat.pow_le_pow_left (Nat.add_le_add_right querySmall 1) d₁))
  have total : t≤clock_ N:=by unfold clock_;omega
  have answer : f y=∑x,(g x).val:=(semantics w n ps N hn hg legal g means).1
  simp only [CountBits.file] at bytes
  rw [answer] at bytes
  refine ⟨t,total.trans (bound N),stopped,?_,?_⟩
  · exact (view (Fin.last (Counter.Streams.T 13))).1.trans position
  intro z b
  have tape:=(view (Fin.last (Counter.Streams.T 13))).2
  exact (congrArg (fun c=>c z b) tape).trans (bytes z b)

#print axioms canonical_file
end Paper7.NativeArithmeticFile.Threshold.Query

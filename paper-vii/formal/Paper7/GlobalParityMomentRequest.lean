import Paper7.GlobalParityMomentFilter
import Paper7.GlobalParityOrdinaryProof

/-! A single source-relative transducer prints every selected moment
request. All private witnesses remain free until verification; the
physical least significant bit has the prescribed moment coordinate. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open GlobalParityBinaryTower GlobalParityBinaryQuadratic GlobalParityFieldArithmetic
open QuadraticVerifier.RankReduction.Tape NativeBinary PermissionFixedPhysicalMap
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
structure Probe where
  x:Input
  n:ℕ
  pos:0<n
  j:ℕ
  a:Fin (width (level n))
def M:Term 4:=.var 0
def E:Term 4:=.var 1
def P:Term 4:=.var 2
def N:Term 4:=.var 3
def args:Fin 3→Term 4:=![M,P,N]
def v (r:Probe):Fin 4→ℕ:=![width (level r.n),r.j.size,r.x.1,r.n]
def pub (r:Probe):=payload (level r.n) r.a (NativeJetBinaryPower.binary r.j) (List.ofFn r.x.2)
def requestInput (r:Probe):=NativeBoolean.ParameterStream.binarySource (by decide:4≤123) (v r) (pub r)
def setup (r:Probe):GlobalParityPaddedRequest.Public (baseAt M E P):=⟨v r,pub r,by
  change width (level r.n)+r.j.size+r.x.1=(dualBits (mask _ _)++NativeJetBinaryPower.binary r.j++List.ofFn r.x.2).length
  simp only [List.length_append,dualBits,List.length_ofFn,NativeJetBinaryPower.binary_length]⟩
def yes (V:Verifier) (x:Input) (n:ℕ):= {w:Fin n→Bool//Witness.verify V x w=true}
def label (x:Fin n→Bool):=element (level n) (List.ofFn x)
def filter (r:Probe) (w:Fin r.n→Bool):=bit ((tower (level r.n)).coords ((label w)^r.j) r.a)
def counted (V:Verifier) (r:Probe):=Nat.card {w:Fin r.n→Bool//filter r w && Witness.verify V r.x w}
theorem verdict (V:Verifier) (r:Probe) (w:Fin r.n→Bool):
    rows 0 (memory (pub r++List.ofFn w))
      ((singleCode (GlobalParityOrdinary.verifier V) args M E P N (P.plus N)).rows (v r))
      ((momentAt M E P).eval (v r))=(filter r w && Witness.verify V r.x w):=by
  have test:=single (GlobalParityOrdinary.verifier V) args M E P N (P.plus N) (v r) _ r.a
    (NativeJetBinaryPower.binary r.j) (List.ofFn r.x.2) (List.ofFn w) rfl
    (NativeJetBinaryPower.binary_length _).symm List.length_ofFn.symm List.length_ofFn.symm
    (by rw [List.length_ofFn];exact (widths r.n r.pos).1)
  rw [binary_exponent] at test
  have check:=GlobalParityOrdinary.run_ V r.x r.n (level r.n) (0,0) w
  have same:Family.Window.args args (v r)=GlobalParityOrdinary.values (level r.n) r.n r.x.1:=by funext j;fin_cases j <;> rfl
  rw [same] at test
  exact test.trans (congrArg (_ && ·) check)
theorem requests (V:Verifier):∃file:Probe→Input,Computed requestInput file ∧
    ∀r,GlobalParityWholeRequest.Answers (file r) (counted V r):=by
  let F:=singleCode (GlobalParityOrdinary.verifier V) args M E P N (P.plus N)
  obtain ⟨q,⟨Z,d,A,e,pr⟩,ok⟩:=GlobalParityPaddedRequest.requested F (by decide:4≤123) (baseAt M E P) N (momentAt M E P)
  refine ⟨fun r=>q (setup r),⟨Z,d,A,e,fun r=>pr (setup r)⟩,?_⟩;intro r
  have eq:Nat.card {x:Fin r.n→Bool//rows 0 (memory (pub r++List.ofFn x)) (F.rows (v r)) ((momentAt M E P).eval (v r))=true}=counted V r:=by
    apply Nat.card_congr;apply Equiv.subtypeEquivRight;intro w;rw [verdict]
  rw [←eq];exact ok (setup r)
#print axioms requests
end Paper7.GlobalParityMoment
end

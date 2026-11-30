import Paper7.CircuitLanguageCountSourcePhysical
import Paper7.CircuitLanguageCountBinaryPrinter
import Paper7.CircuitLanguageCountBooleanDAG
import Paper7.CircuitLanguagePhysicalOutputs
import Paper7.CircuitLanguageDecoderTape
import Paper7.ReductionPolynomialSize

/-! Genuine parsimonious many-one reduction, with a single raw binary
input, two real machine phases, fully materialized canonical output,
and a polynomial depending only on the original fixed verifier/width. -/
namespace Paper7.CircuitLanguages.Preparation.CountCompiler
open WordSimulation.MultiTape CounterCode.Stmt.Emitter UniformTableau ReductionLanguages NativeBoolean

def query (V : Verifier) (E : Term 1) (x : Input):=BinaryCode.query (target V x (E.eval (Fixed.values x.1)))

theorem generated (V : Verifier) (E : Term 1):∃D : Decider,∃out : Fin D.k,∃A d : ℕ,
    PrintsWithin D out (query V E) (fun n=>A*(n+1)^d) ∧ ∀x,(query V E x).1≤A*(x.1+1)^d:=by
  obtain ⟨D,i,a,b,first⟩:=Source.printed E
  obtain ⟨S,j,g,u,v,second,file⟩:=downstream V
  let P:=fun n=>a*(n+1)^b
  let Q:=fun n=>u*(n+1)^v
  let R:=fun n=>Q (n+P n)
  let T:=fun n=>P n+1+R n
  have fit (x : Input):(Source.incoming E x).1≤x.1+P x.1:=Decoder.size (first x)
  have close:=compose first second (W:=R) (fun x=>Nat.mul_le_mul_left u (Nat.pow_le_pow_left (Nat.add_le_add_right (fit x) 1) v))
  have eq:g ∘ Source.incoming E=query V E:=by funext x;exact file x _
  rw [eq] at close
  have price:PolyBound (fun n=>n+T n):=by
    unfold T R Q P
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,e,limit⟩:=price
  refine ⟨call D i S,slot i j,C,e,?_,?_⟩
  · intro x;obtain ⟨t,ht,rest⟩:=close x
    exact ⟨t,ht.trans ((Nat.le_add_left (T x.1) x.1).trans (limit x.1)),rest⟩
  · intro x;exact (Decoder.size (close x)).trans (limit x.1)

def witnessCount (c d n : ℕ):=c*(n+1)^d
def circuit (V : Verifier) (c d : ℕ) (x : Input):=target V x (witnessCount c d x.1)
theorem physical (V : Verifier) (c d : ℕ):∃D : Decider,∃out : Fin D.k,∃C e : ℕ,
    PrintsWithin D out (fun x=>BinaryCode.query (circuit V c d x)) (fun n=>C*(n+1)^e) ∧
    ∀x,(BinaryCode.query (circuit V c d x)).1≤C*(x.1+1)^e:=by
  obtain ⟨D,out,C,e,tapes,length⟩:=generated V (Fixed.polynomial c d)
  have eq:query V (Fixed.polynomial c d)=(fun x=>BinaryCode.query (circuit V c d x)):=by
    funext x;unfold query circuit witnessCount;rw [Fixed.polynomial_value]
  rw [eq] at tapes length
  exact ⟨D,out,C,e,tapes,length⟩

theorem exact (V : Verifier) (c d : ℕ) (x : Input):let D:=circuit V c d x
    D.inputs=witnessCount c d x.1 ∧ D.precision=1 ∧ readDescription D.write=some D ∧
    Valid (Evaluation.base D.inputs) D.body ∧
    (∀y : Fin D.inputs→Bool,BooleanDAG.eval D.inputs D.body y=true ↔ Accepts V.decider (pair x y)) ∧
    BooleanDAG.count D.inputs D.body=paths V c d x:=by
  let m:=witnessCount c d x.1
  let ops_:=(target V x m).body
  have point (y : Fin m→Bool):BooleanDAG.eval m ops_ y=true ↔ Accepts V.decider (pair x y):=
    (BooleanDAG.semantic m ops_ y).symm.trans (target_value V x y)
  exact ⟨rfl,rfl,description_read _,target_legal V x m,point,Nat.card_congr (Equiv.subtypeEquivRight point)⟩

def IsCount (O : Input→ℕ):Prop:=∀D : Description,D.precision=1→Valid (Evaluation.base D.inputs) D.body→
    O (BinaryCode.query D)=BooleanDAG.count D.inputs D.body

theorem realize {O : Input→ℕ} (canonical : IsCount O) (V : Verifier) (c d : ℕ):
    ∃D : Decider,∃out : Fin D.k,∃C e : ℕ,
      PrintsWithin D out (fun x=>BinaryCode.query (circuit V c d x)) (fun n=>C*(n+1)^e) ∧
      ∀x,(BinaryCode.query (circuit V c d x)).1≤C*(x.1+1)^e ∧ O (BinaryCode.query (circuit V c d x))=paths V c d x:=by
  obtain ⟨D,out,C,e,printer,len⟩:=physical V c d
  refine ⟨D,out,C,e,printer,?_⟩
  intro x;obtain ⟨_,one,_,legal_,_,num⟩:=exact V c d x
  exact ⟨len x,(canonical _ one legal_).trans num⟩

theorem complete : ∃O : Input→ℕ,SharpP O ∧ IsCount O ∧ ∀f : Input→ℕ,SharpP f→
    ∃D : Decider,∃out : Fin D.k,∃g : Input→Input,∃C e : ℕ,PrintsWithin D out g (fun n=>C*(n+1)^e) ∧
      ∀x,(g x).1≤C*(x.1+1)^e ∧ O (g x)=f x:=by
  obtain ⟨O,member,canonical⟩:=BooleanDAG.original
  refine ⟨O,member,canonical,?_⟩
  rintro f ⟨V,c,d,same⟩
  obtain ⟨D,out,C,e,prints,works⟩:=realize canonical V c d
  exact ⟨D,out,_,C,e,prints,fun x=>⟨(works x).1,(works x).2.trans (same x).symm⟩⟩

end Paper7.CircuitLanguages.Preparation.CountCompiler
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.exact
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.complete


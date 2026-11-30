import Paper7.CircuitBlocksD2HeightFields
import Paper7.CircuitBlocksD2TimedRoots
import Paper7.NativePublicNumberFiles
import Paper7.NativeSignedArrayResize
import Paper7.NativeRadixOriginalEntry
import Paper7.NativeBivariateEvaluateFile

/-! The original D6a data contain the graph, all declared local heights,
the actual signed coefficients of the monic relation, and the local
program archive. Every derived radix and working width is printed from
those data by a fixed ordinary machine. -/
noncomputable section
namespace Paper7.NativeAlgebraD2
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.BareGraph
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeIntegerPolynomial NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators Polynomial

structure Given where
  g:Data
  n:ℕ
  fb:ℕ
  f:Polynomial ℤ
  monic:f.Monic
  degree:f.natDegree=n+1
  modulusHeight:∀i:Fin (n+1),(f.coeff i).natAbs≤2^fb
  bounds:Fin (g.V+g.H)→ℕ
  archive:Files.Word

def Given.modulus (x:Given):Fin (x.n+1)→ℤ:=PermissionCompanionPolynomial.coeffs x.f
def Given.count (x:Given):ℕ:=x.g.V+x.g.H
def Given.params (x:Given):Fin 5→ℕ:=![x.g.E,x.g.V,x.g.H,x.n,x.fb]
def Given.modFile (x:Given):Files.Word:=NativeMonicHorner.coefficients (x.fb+2) x.n x.modulus
def Given.source (x:Given):Files.Word:=
  pair (tuple x.params) (pair (Heights.fields x.bounds) (pair x.modFile (pair x.g.raw x.archive)))
def Given.radix (x:Given):ℕ:=digitBound x.g.E x.count (x.n+1) x.bounds
def Given.length_ (x:Given):ℕ:=x.count*x.n+1
def Given.width (x:Given):ℕ:=NativeMonicHorner.precision x.radix x.fb x.length_
def Given.budget (x:Given):ℕ:=x.length_*(x.radix+1)
def Given.localBits (x:Given):ℕ:=(x.radix+1)*(x.n+1)
def Given.task (x:Given):=container x.budget x.g x.source
def Given.request (x:Given):Files.Word:=Batch.Measured.bare x.task
def Given.main (x:Given):ℕ:=x.g.E+x.count+(x.n+1)+x.fb+(∑i,x.bounds i)+x.g.raw.length+x.archive.length

theorem parameter (i:Fin 5):Prints Given.source (fun x=>tally (x.params i)):=
  (copy Given.source).first.then_ (tuple_field Given.params i)

theorem height_sum:Prints Given.source (fun x=>tally (∑i,x.bounds i)):=by
  apply ((copy Given.source).second.first.then_
    (substitute (fun x:Given=>Heights.fields x.bounds) Heights.keep)).congr
  intro x;exact Heights.total x.bounds

def maxT:Term 5:=let r:Term 5:=(.var 3:Term 5).plus (.constant 1)
  r.plus ((.constant 2:Term 5).minus r)

theorem logarithm:Prints Given.source (fun x=>tally (Nat.clog 2 (max 2 (x.n+1)))):=by
  have p:Prints Given.source (fun x=>tally (max 2 (x.n+1))):=
    (term Given.source (by decide:5≤252) Given.params parameter maxT).congr (fun x=>by
      congr 1
      change x.n+1+(2-(x.n+1))=max 2 (x.n+1)
      omega)
  exact NativePublicNumbers.logarithm_from Given.source _ (fun _=>by omega) p

def Given.env (x:Given):Fin 7→ℕ:=
  ![x.g.E,x.g.V,x.g.H,x.n,x.fb,∑i,x.bounds i,Nat.clog 2 (max 2 (x.n+1))]

theorem env_field (i:Fin 7):Prints Given.source (fun x=>tally (x.env i)):=by
  fin_cases i
  · exact parameter 0
  · exact parameter 1
  · exact parameter 2
  · exact parameter 3
  · exact parameter 4
  · exact height_sum
  · exact logarithm

def countT:Term 7:=(.var 1:Term 7).plus (.var 2)
def radixT:Term 7:=(((.var 0:Term 7).plus (.var 5)).plus (countT.times (.var 6))).plus (.constant 1)
def lengthT:Term 7:=(countT.times (.var 3)).plus (.constant 1)
def widthT:Term 7:=(radixT.plus (lengthT.times ((.var 4:Term 7).plus (.constant 2)))).plus (.constant 2)
def budgetT:Term 7:=lengthT.times (radixT.plus (.constant 1))
def localT:Term 7:=(radixT.plus (.constant 1)).times ((.var 3:Term 7).plus (.constant 1))
def crtT:Term 7:=let u:=budgetT.plus (.constant 2)
  let cap:=((Term.constant 16).times (u.times u)).plus (.constant 1)
  (cap.times cap).plus (.constant 1)

theorem dimensions:
    Prints Given.source (fun x=>tally x.radix) ∧
    Prints Given.source (fun x=>tally x.length_) ∧
    Prints Given.source (fun x=>tally x.width) ∧
    Prints Given.source (fun x=>tally x.budget) ∧
    Prints Given.source (fun x=>tally x.localBits) ∧
    Prints Given.source (fun x=>tally (NativeIntegerCRT.width x.budget)):=by
  have exec:=term Given.source (by decide:7≤252) Given.env env_field
  refine ⟨(exec radixT).congr ?_,(exec lengthT).congr ?_,(exec widthT).congr ?_,
    (exec budgetT).congr ?_,(exec localT).congr ?_,(exec crtT).congr ?_⟩
  all_goals intro x;congr 1
  all_goals simp only [radixT,lengthT,widthT,budgetT,localT,crtT,countT,Term.plus,
    Term.times_value,Term.eval,Bin.eval,Given.env,Matrix.cons_val]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · unfold NativeIntegerCRT.width NormalBarrier.Isolation.cap Given.budget Given.length_
      Given.radix digitBound Given.count
    rw [pow_two,pow_two]

theorem prepared:Prints Given.source Given.request:=by
  have graph:Prints Given.source (fun x=>x.g.raw):=(copy Given.source).second.second.second.first
  have payload:Prints Given.source (fun x=>x.task.raw):=graph.both (copy Given.source)
  apply frame Given.source (by decide:5≤252) (fun x=>Batch.Measured.params_ x.task) _ _ payload
  intro i;fin_cases i
  · exact dimensions.2.2.2.1
  · exact parameter 0
  · exact parameter 1
  · exact parameter 2
  · exact payload.length_

end Paper7.NativeAlgebraD2
#print axioms Paper7.NativeAlgebraD2.dimensions
#print axioms Paper7.NativeAlgebraD2.prepared

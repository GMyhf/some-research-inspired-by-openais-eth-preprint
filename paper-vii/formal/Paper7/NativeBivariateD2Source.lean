import Paper7.NativeAlgebraD2Source
import Paper7.NativeBivariateUnrestricted

noncomputable section
namespace Paper7.NativeBivariateD2
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.BareGraph
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeIntegerPolynomial NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators Polynomial

structure Given extends NativeAlgebraD2.Given where
  ell:ℕ
  positive:0<ell
  precision:ℕ

def Given.count (x:Given):ℕ:=x.g.V+x.g.H
def Given.modulus (x:Given):Fin (x.n+1)→ℤ:=x.toGiven.modulus
def Given.params (x:Given):Fin 2→ℕ:=![x.ell,x.precision]
def Given.source (x:Given):Files.Word:=pair x.toGiven.source (tuple x.params)
def Given.radix (x:Given):ℕ:=digitBound x.g.E x.count ((x.n+1)*x.ell) x.bounds
def Given.u (x:Given):ℕ:=x.count*x.n+1
def Given.v (x:Given):ℕ:=x.count*(x.ell-1)+x.ell
def Given.length_ (x:Given):ℕ:=x.u*x.v
def Given.budget (x:Given):ℕ:=x.length_*(x.radix+1)
def Given.localBits (x:Given):ℕ:=(x.radix+1)*(x.u*x.ell)
def Given.task (x:Given):=container x.budget x.g x.source
def Given.request (x:Given):Files.Word:=Batch.Measured.bare x.task
def Given.main (x:Given):ℕ:=x.toGiven.main+x.ell+x.precision

theorem base_parameter (i:Fin 5):Prints Given.source (fun x=>tally (x.toGiven.params i)):=
  (copy Given.source).first.then_ ((NativeAlgebraD2.parameter i).reindex Given.toGiven)

theorem parameter (i:Fin 2):Prints Given.source (fun x=>tally (x.params i)):=
  (copy Given.source).second.then_ (tuple_field Given.params i)

theorem height_sum:Prints Given.source (fun x=>tally (∑i,x.bounds i)):=
  (copy Given.source).first.then_ (NativeAlgebraD2.height_sum.reindex Given.toGiven)

def Given.preEnv (x:Given):Fin 7→ℕ:=![x.g.E,x.g.V,x.g.H,x.n,x.fb,x.ell,x.precision]

theorem pre_field (i:Fin 7):Prints Given.source (fun x=>tally (x.preEnv i)):=by
  fin_cases i
  · exact base_parameter 0
  · exact base_parameter 1
  · exact base_parameter 2
  · exact base_parameter 3
  · exact base_parameter 4
  · exact parameter 0
  · exact parameter 1

def maxT:Term 7:=let r:Term 7:=((.var 3:Term 7).plus (.constant 1)).times (.var 5)
  r.plus ((.constant 2:Term 7).minus r)

theorem logarithm:Prints Given.source (fun x=>tally (Nat.clog 2 (max 2 ((x.n+1)*x.ell)))):=by
  have p:Prints Given.source (fun x=>tally (max 2 ((x.n+1)*x.ell))):=
    (term Given.source (by decide:7≤252) Given.preEnv pre_field maxT).congr (fun x=>by
      congr 1
      simp only [maxT,Term.plus,Term.minus,Term.times_value,Term.eval,Bin.eval,Given.preEnv,Matrix.cons_val]
      omega)
  exact NativePublicNumbers.logarithm_from Given.source _ (fun _=>by omega) p

def Given.env (x:Given):Fin 9→ℕ:=
  ![x.g.E,x.g.V,x.g.H,x.n,x.fb,x.ell,x.precision,∑i,x.bounds i,Nat.clog 2 (max 2 ((x.n+1)*x.ell))]

theorem env_field (i:Fin 9):Prints Given.source (fun x=>tally (x.env i)):=by
  fin_cases i
  · exact base_parameter 0
  · exact base_parameter 1
  · exact base_parameter 2
  · exact base_parameter 3
  · exact base_parameter 4
  · exact parameter 0
  · exact parameter 1
  · exact height_sum
  · exact logarithm

def countT:Term 9:=(.var 1:Term 9).plus (.var 2)
def radixT:Term 9:=(((.var 0:Term 9).plus (.var 7)).plus (countT.times (.var 8))).plus (.constant 1)
def uT:Term 9:=(countT.times (.var 3)).plus (.constant 1)
def vT:Term 9:=(countT.times ((.var 5:Term 9).minus (.constant 1))).plus (.var 5)
def lengthT:Term 9:=uT.times vT
def budgetT:Term 9:=lengthT.times (radixT.plus (.constant 1))
def localT:Term 9:=(radixT.plus (.constant 1)).times (uT.times (.var 5))
def crtT:Term 9:=let b:=budgetT.plus (.constant 2)
  let cap:=((Term.constant 16).times (b.times b)).plus (.constant 1)
  (cap.times cap).plus (.constant 1)

theorem dimensions:
    Prints Given.source (fun x=>tally x.radix) ∧
    Prints Given.source (fun x=>tally x.u) ∧
    Prints Given.source (fun x=>tally x.v) ∧
    Prints Given.source (fun x=>tally x.length_) ∧
    Prints Given.source (fun x=>tally x.budget) ∧
    Prints Given.source (fun x=>tally x.localBits) ∧
    Prints Given.source (fun x=>tally (NativeIntegerCRT.width x.budget)):=by
  have exec:=term Given.source (by decide:9≤252) Given.env env_field
  refine ⟨(exec radixT).congr ?_,(exec uT).congr ?_,(exec vT).congr ?_,
    (exec lengthT).congr ?_,(exec budgetT).congr ?_,(exec localT).congr ?_,(exec crtT).congr ?_⟩
  all_goals intro x;congr 1
  all_goals simp only [radixT,uT,vT,lengthT,budgetT,localT,crtT,countT,Term.plus,Term.minus,
    Term.times_value,Term.eval,Bin.eval,Given.env,Matrix.cons_val]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · unfold NativeIntegerCRT.width NormalBarrier.Isolation.cap Given.budget Given.length_
      Given.radix digitBound Given.count Given.u Given.v
    rw [pow_two,pow_two]
    rfl

theorem prepared:Prints Given.source Given.request:=by
  have graph:Prints Given.source (fun x=>x.g.raw):=(copy Given.source).first.second.second.second.first
  have payload:Prints Given.source (fun x=>x.task.raw):=graph.both (copy Given.source)
  apply frame Given.source (by decide:5≤252) (fun x=>Batch.Measured.params_ x.task) _ _ payload
  intro i;fin_cases i
  · exact dimensions.2.2.2.2.1
  · exact base_parameter 0
  · exact base_parameter 1
  · exact base_parameter 2
  · exact payload.length_

end Paper7.NativeBivariateD2
#print axioms Paper7.NativeBivariateD2.dimensions
#print axioms Paper7.NativeBivariateD2.prepared

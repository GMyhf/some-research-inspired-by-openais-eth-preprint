import Paper7.LowerNewtonBitEnvelope

/-! The costed end-to-end P3 instance. Both the calculated label of each
cached query and its semantics are tied to the original program executions. -/

namespace Paper7.LowerNewton.FactorialSupport

open Paper7.FinitePrecision Paper7.DenseNewton Paper7.TreeDescent Paper7.HomogeneousCompilation
open scoped BigOperators

def observed {last : Fin r → ℕ} (p : ℕ) (data : Vector (Call p m) (rows last p).length)
    (x : ClosedBox last) (j : Fin m) : Work (Word p) :=
  let route := search x (rows last p)
  let v := if ok : route.value<(rows last p).length then data[route.value].value[j] else 0
  ⟨v,route.operations⟩

theorem observed_value {last : Fin r → ℕ} (p : ℕ) (d : Vector (Call p m) (rows last p).length)
    (x : ClosedBox last) (j : Fin m) : (observed p d x j).value=cached last p d x j := by
  dsimp only [observed,cached]
  simp only [(search_result x (rows last p)).1]

def realGraph {last : Fin r → ℕ} {I : Type*} (p : ℕ) (encode : ClosedBox last → Work I)
    (program : I → Work (Vector (Word p) m)) : Circuit ℤ (Fin r) (Fin m) :=
  let d := collectCalls last p encode program
  compiled (fun x j => (observed p d x j).value)

theorem real_graph {last : Fin r → ℕ} {I : Type*} (p : ℕ) (encode : ClosedBox last → Work I)
    (program : I → Work (Vector (Word p) m)) :
    realGraph p encode program=(acquire last p encode program).graph := by
  apply compiled_same
  intro i j
  exact observed_value .. 

theorem original_charged {last : Fin r → ℕ} {I : Type*} {p m : ℕ} (hp : 0<p)
    (encode : ClosedBox last → Work I) (program : I → Work (Vector (Word p) m))
    (cell : CoordinateGates p (source encode program)) :
    let out := acquire last p encode program
    let graph := realGraph p encode program
    let k := Fintype.card {x : ClosedBox last // retained p x}
    out.queries=k ∧
    out.encoding=∑ i : Fin (rows last p).length, (encode (rows last p)[i]).operations ∧
    out.execution=∑ i : Fin (rows last p).length, (program (encode (rows last p)[i]).value).operations ∧
    graph.gates≤3*(r+m+1)*k ∧
    (∀x : ClosedBox last, ∀ j, graph.evalMap (Int.castRingHom (Word p)) (fun i=>(x i).val) j=
      (program (encode x).value).value[j]) ∧
    (∃ C e : ℕ, ∀ d : Problem, outsideBits d ≤ C*(scale d+1)^e) ∧
    (found last p).steps≤(r+1)*(2*p-1+3)*k ∧
    (∀ x : ClosedBox last, (search x (rows last p)).operations ≤ 1+k*(nodeFee last+2)) := by
  dsimp only
  have c := charged encode program
  refine ⟨c.1,c.2.1,c.2.2,?_,?_,polynomial_bits,?_,?_⟩
  · rw [real_graph]
    change (compiled (cached last p (collectCalls last p encode program))).gates≤_
    rw [←calls last p]
    exact gate_cost _
  · intro x j
    rw [real_graph]
    exact actual_program encode program cell x j
  · rw [←calls last p]
    exact work last p hp
  · intro x
    rw [←calls last p]
    exact (search_result x _).2

end Paper7.LowerNewton.FactorialSupport
#print axioms Paper7.LowerNewton.FactorialSupport.original_charged

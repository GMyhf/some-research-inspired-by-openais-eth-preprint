import Paper7.WordMultiTapeEmitterTermControl
import Paper7.WordMultiTapeBooleanRecords

/-! Source descriptions consist of finite row templates, actual
coordinate arithmetic, loops, and comparisons. The same source can
be rendered as RAM records or immutable Boolean gates. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
open Interpreter

def Term.rename (f : Fin m→Fin k) : Term m→Term k
  | .var i=>.var (f i) | .constant n=>.constant n | .bin o a b=>.bin o (a.rename f) (b.rename f)
theorem Term.renamed (E : Term m) (f : Fin m→Fin k) (v : Fin k→ℕ) :
    (E.rename f).eval v=E.eval (v ∘ f):=by induction E <;> simp_all [Term.rename,Term.eval]

def Term.up (e : Term k):=e.rename Fin.castSucc
theorem Term.lifted (E : Term k) (v : Fin k→ℕ) (j : ℕ) : E.up.eval (extend v j)=E.eval v:=by
  rw [Term.up,Term.renamed]
  have eq : extend v j ∘ Fin.castSucc=v:=by funext i;simp [extend]
  rw [eq]

inductive Family : ℕ→Type where
  | empty : Family k
  | gate (x y d : Term k) (lut : Fin 16) : Family k
  | seq (a b : Family k) : Family k
  | each (n : Term k) (each : Family (k+1)) : Family k
  | branch (x y : Term k) (yes no : Family k) : Family k
  | local_ (v : Term k) (body : Family (k+1)) : Family k

def Family.rows : {k : ℕ}→Family k→(Fin k→ℕ)→List Row
  | _,.empty,_=>[]
  | _,.gate x y d o,v=>[⟨x.eval v,y.eval v,d.eval v,o⟩]
  | _,.seq a b,v=>a.rows v++b.rows v
  | _,.each n f,v=>(List.range (n.eval v)).flatMap (fun j=>f.rows (extend v j))
  | _,.branch x y a b,v=>if x.eval v=y.eval v then a.rows v else b.rows v
  | _,.local_ x f,v=>f.rows (extend v (x.eval v))

abbrev Renderer (Z : Type):=∀{n : ℕ},Term n→Term n→Term n→Term n→Fin 16→Printer Z n

def Family.render (f : Renderer Z) : {k : ℕ}→Family k→Term k→Printer Z k
  | _,.empty,_=>Emitter.empty
  | _,.gate x y d o,w=>f w x y d o
  | _,.seq a b,w=>append (a.render f w) (b.render f w)
  | _,.each n a,w=>forBound n (a.render f w.up)
  | _,.branch x y a b,w=>ifEq x y (a.render f w) (b.render f w)
  | _,.local_ v a,w=>withTerm v (a.render f w.up)

theorem Family.rendered (f : Renderer Z) (one : ℕ→Row→List Z)
    (correct : ∀{k : ℕ} (w x y d : Term k) (o : Fin 16) (v : Fin k→ℕ),
      (f w x y d o).text v=one (w.eval v) ⟨x.eval v,y.eval v,d.eval v,o⟩)
    (A : Family k) (w : Term k) (v : Fin k→ℕ) :
    (A.render f w).text v=(A.rows v).flatMap (one (w.eval v)):=by
  induction A with
  | empty=>rfl
  | gate x y d o=>simp only [render,correct,rows,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  | seq a b ha hb=>simp only [render,append,ha,hb,rows,List.flatMap_append]
  | each n a ih=>
    simp only [render,repeated,ih,Term.lifted,rows,List.flatMap_assoc]
  | branch x y a b ha hb=>simp only [render,eq_test,ha,hb,rows];split <;> rfl
  | local_ x a ih=>simp only [render,term_value,ih,Term.lifted,rows]

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Family.rendered

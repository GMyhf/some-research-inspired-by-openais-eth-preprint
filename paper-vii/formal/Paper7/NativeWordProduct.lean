import Paper7.NativeBinaryMultiplyTemplate
import Paper7.NativeBinaryWords
import Paper7.NativeBinaryCopy

namespace Paper7.NativeWordProduct
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def productT (w d:Term h):Term h:=accTerm d w w
def carryT (w d:Term h):Term h:=(productT w d).plus w
def update (w a c d:Term h):Family h:=
  .seq (mulTemplate w w a c d (carryT w d)) (copyTemplate w (productT w d) c)

theorem updated (w a c d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x y:Word (w.eval v))
    (af:a.eval v+w.eval v≤d.eval v) (cf:c.eval v+w.eval v≤d.eval v)
    (ax:view m (a.eval v) (w.eval v)=encode (w.eval v) x)
    (cy:view m (c.eval v) (w.eval v)=encode (w.eval v) y):
    let out:=rows 0 m ((update w a c d).rows v)
    (∀i:ℕ,i<d.eval v → (i<c.eval v ∨ c.eval v+w.eval v≤ i) → out i=m i) ∧
      view out (c.eval v) (w.eval v)=encode (w.eval v) (x*y):=by
  have pv:(productT w d).eval v=acc (d.eval v) (w.eval v) (w.eval v):=acc_term ..
  have cv:(carryT w d).eval v=acc (d.eval v) (w.eval v) (w.eval v)+w.eval v:=by
    change (productT w d).eval v+w.eval v=_
    rw [pv]
  have later:d.eval v≤acc (d.eval v) (w.eval v) (w.eval v):=by unfold acc;omega
  let mid:=rows 0 m (mulRows (w.eval v) (w.eval v) (a.eval v) (c.eval v) (d.eval v) ((carryT w d).eval v))
  have value:=word_mul (w.eval v) (a.eval v) (c.eval v) (d.eval v) ((carryT w d).eval v) m x y af cf (by rw [cv]) ax cy
  have old:∀i:ℕ,i<d.eval v → mid i=m i:=fun i hi=>mul_old (w.eval v) (w.eval v) (a.eval v) (c.eval v) (d.eval v) ((carryT w d).eval v) m af cf (by rw [cv]) i hi
  simp only [update,Family.rows,rows_append,mul_template,copy_template,pv]
  exact ⟨fun i hi away=>(copy_other _ _ _ _ mid away).trans (old i hi),
    (copy_value _ _ _ mid (Or.inr (cf.trans later))).trans value⟩

end Paper7.NativeWordProduct
#print axioms Paper7.NativeWordProduct.updated

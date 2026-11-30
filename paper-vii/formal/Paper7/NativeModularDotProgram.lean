import Paper7.NativeModularDot

namespace Paper7.NativeModularDot
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def program (w count c modulus d:Term h) (left right:Term (h+1)):Family h:=
  .seq (zeroTemplate w c) (loop w count c modulus d left right)

theorem computed (w count c modulus d:Term h) (left right:Term (h+1)) (v:Fin h→ℕ)
    (m:ℤ→Bool) (n:ℕ) (x y:ℕ→ℕ)
    (positive:0<n) (fitModulus:n<2^w.eval v)
    (bounded:∀a<n,∀b<n,∀z<n,a*b+z<2^w.eval v)
    (cf:c.eval v+w.eval v≤d.eval v) (nf:modulus.eval v+w.eval v≤c.eval v)
    (fitLeft:∀i<count.eval v,left.eval (extend v i)+w.eval v≤c.eval v)
    (fitRight:∀i<count.eval v,right.eval (extend v i)+w.eval v≤c.eval v)
    (xb:∀i<count.eval v,x i<n) (yb:∀i<count.eval v,y i<n)
    (rawLeft:∀i<count.eval v,view m (left.eval (extend v i)) (w.eval v)=BitStream.low (w.eval v) (x i) [])
    (rawRight:∀i<count.eval v,view m (right.eval (extend v i)) (w.eval v)=BitStream.low (w.eval v) (y i) [])
    (rawModulus:view m (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n []):
    let out:=rows 0 m ((program w count c modulus d left right).rows v)
    (∀ i:ℕ,i < d.eval v → (i < c.eval v ∨ c.eval v+w.eval v ≤ i) → out i=m i) ∧
      view out (c.eval v) (w.eval v)=BitStream.low (w.eval v) (prefixSum n x y (count.eval v)) []:=by
  let start:=rows 0 m (zeroRows (w.eval v) (c.eval v))
  have old:∀i:ℕ,i<c.eval v → start i=m i:=fun i hi=>map_old _ _ _ _ _ _ i hi
  have initial:=zero_value (w.eval v) (c.eval v) m
  have xl:∀i<count.eval v,view start (left.eval (extend v i)) (w.eval v)=BitStream.low (w.eval v) (x i) []:=
    fun i hi=>(below_view m start (c.eval v) _ _ old (fitLeft i hi)).trans (rawLeft i hi)
  have yr:∀i<count.eval v,view start (right.eval (extend v i)) (w.eval v)=BitStream.low (w.eval v) (y i) []:=
    fun i hi=>(below_view m start (c.eval v) _ _ old (fitRight i hi)).trans (rawRight i hi)
  have nn:view start (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n []:=
    (below_view m start (c.eval v) _ _ old nf).trans rawModulus
  have run_:=iterated w count c modulus d left right v start n x y positive fitModulus bounded cf nf
    fitLeft fitRight xb yb xl yr nn initial (count.eval v) le_rfl
  simp only [program,Family.rows,rows_append,zero_template,loop]
  exact ⟨fun i hi away=>(run_.1 i hi away).trans (map_outside _ _ _ _ _ m i away),run_.2⟩

end Paper7.NativeModularDot
#print axioms Paper7.NativeModularDot.computed

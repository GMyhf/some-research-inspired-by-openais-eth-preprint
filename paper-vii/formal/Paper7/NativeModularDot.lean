import Paper7.NativeModularUpdate

namespace Paper7.NativeModularDot
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open scoped BigOperators

def prefixSum (n:ℕ) (x y:ℕ→ℕ) (j:ℕ):ℕ:=(∑i∈Finset.range j,x i*y i)%n

theorem next (n:ℕ) (x y:ℕ→ℕ) (j:ℕ):prefixSum n x y (j+1)=(x j*y j+prefixSum n x y j)%n:=by
  simp only [prefixSum,Finset.sum_range_succ,Nat.add_mod,Nat.mod_mod,Nat.add_comm]

def body (w c modulus d:Term h) (left right:Term (h+1)):Family (h+1):=
  NativeModularAffine.update w.up left right c.up modulus.up d.up
def loop (w count c modulus d:Term h) (left right:Term (h+1)):Family h:=.each count (body w c modulus d left right)
def steps (w c modulus d:Term h) (left right:Term (h+1)) (v:Fin h→ℕ) (j:ℕ):List Row:=
  (List.range j).flatMap (fun i=>(body w c modulus d left right).rows (extend v i))

theorem iterated (w count c modulus d:Term h) (left right:Term (h+1)) (v:Fin h→ℕ)
    (m:ℤ→Bool) (n:ℕ) (x y:ℕ→ℕ)
    (positive:0<n) (fitModulus:n<2^w.eval v)
    (bounded:∀a<n,∀b<n,∀z<n,a*b+z<2^w.eval v)
    (cf:c.eval v+w.eval v≤d.eval v) (nf:modulus.eval v+w.eval v≤c.eval v)
    (fitLeft:∀i<count.eval v,left.eval (extend v i)+w.eval v≤c.eval v)
    (fitRight:∀i<count.eval v,right.eval (extend v i)+w.eval v≤c.eval v)
    (xb:∀i<count.eval v,x i<n) (yb:∀i<count.eval v,y i<n)
    (rawLeft:∀i<count.eval v,view m (left.eval (extend v i)) (w.eval v)=BitStream.low (w.eval v) (x i) [])
    (rawRight:∀i<count.eval v,view m (right.eval (extend v i)) (w.eval v)=BitStream.low (w.eval v) (y i) [])
    (rawModulus:view m (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n [])
    (zero:view m (c.eval v) (w.eval v)=BitStream.low (w.eval v) 0 []) (j:ℕ) (within:j≤count.eval v):
    let out:=rows 0 m (steps w c modulus d left right v j)
    (∀ i:ℕ,i < d.eval v → (i < c.eval v ∨ c.eval v+w.eval v ≤ i) → out i=m i) ∧
      view out (c.eval v) (w.eval v)=BitStream.low (w.eval v) (prefixSum n x y j) []:=by
  induction j with
  | zero=>exact ⟨fun _ _ _=>rfl,by simpa only [prefixSum,Finset.range_zero,Finset.sum_empty,Nat.zero_mod] using zero⟩
  | succ j ih=>
    have previous:=ih (by omega)
    let now:=rows 0 m (steps w c modulus d left right v j)
    have jt:j<count.eval v:=by omega
    have old:∀i:ℕ,i<c.eval v → now i=m i:=fun i hi=>previous.1 i (by omega) (Or.inl hi)
    have xl:view now (left.eval (extend v j)) (w.eval v)=BitStream.low (w.eval v) (x j) []:=
      (below_view m now (c.eval v) _ _ old (fitLeft j jt)).trans (rawLeft j jt)
    have yr:view now (right.eval (extend v j)) (w.eval v)=BitStream.low (w.eval v) (y j) []:=
      (below_view m now (c.eval v) _ _ old (fitRight j jt)).trans (rawRight j jt)
    have nn:view now (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n []:=
      (below_view m now (c.eval v) _ _ old nf).trans rawModulus
    have run_:=NativeModularAffine.updated w.up left right c.up modulus.up d.up (extend v j) now
    repeat rw [Term.lifted] at run_
    have hit:=run_ (x j) (y j) (prefixSum n x y j) n positive
      (bounded _ (xb j jt) _ (yb j jt) _ (Nat.mod_lt _ positive)) fitModulus
      (by have:=fitLeft j jt;omega) (by have:=fitRight j jt;omega) cf (by omega) xl yr previous.2 nn
    have split:steps w c modulus d left right v (j+1)=steps w c modulus d left right v j++
        (body w c modulus d left right).rows (extend v j):=by
      simp only [steps,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [split,rows_append,next]
    exact ⟨fun i hi away=>(hit.1 i hi away).trans (previous.1 i hi away),hit.2⟩

end Paper7.NativeModularDot
#print axioms Paper7.NativeModularDot.iterated

import Paper7.NativeCyclicConvolution
import Paper7.NativeModularDotProgram

namespace Paper7.NativeCyclicMachine
open NativeAKS NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def Rep (w r:ℕ) {n:ℕ} (m:ℤ→Bool) (a:ℕ) (x:Cyclic n r):Prop:=
  ∀i<r,view m (a+w*i) w=BitStream.low w (x (i:ZMod r)).val []

def indexT (r k i:Term h):Term h:=
  (k.minus i).plus (((Term.constant 1).minus ((Term.constant 1).minus (i.minus k))).times ((k.plus r).minus i))

theorem index_value (r k i:Term h) (v:Fin h→ℕ):
    (indexT r k i).eval v=cyclicIndex (r.eval v) (k.eval v) (i.eval v):=by
  simp only [indexT,Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value]
  unfold cyclicIndex
  split_ifs with order
  · have z:i.eval v-k.eval v=0:=by omega
    rw [z,Nat.sub_zero,Nat.sub_self,zero_mul,Nat.add_zero]
  · have first:k.eval v-i.eval v=0:=by omega
    have second:1-(i.eval v-k.eval v)=0:=by omega
    rw [first,second,Nat.sub_zero,one_mul,Nat.zero_add]

def leftT (w a:Term h):Term (h+1):=a.up.plus (w.up.times (.var (Fin.last h)))
def rightT (w r k b:Term h):Term (h+1):=
  b.up.plus (w.up.times (indexT r.up k.up (.var (Fin.last h))))
def cell (w r k a b modulus c d:Term h):Family h:=
  NativeModularDot.program w r c modulus d (leftT w a) (rightT w r k b)

theorem left_value (w a:Term h) (v:Fin h→ℕ) (i:ℕ):
    (leftT w a).eval (extend v i)=a.eval v+w.eval v*i:=by
  simp only [leftT,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,extend,Fin.lastCases_last]

theorem right_value (w r k b:Term h) (v:Fin h→ℕ) (i:ℕ):
    (rightT w r k b).eval (extend v i)=b.eval v+w.eval v*cyclicIndex (r.eval v) (k.eval v) i:=by
  simp only [rightT,Term.plus,Term.eval,Bin.eval,Term.times_value,index_value,Term.lifted,extend,Fin.lastCases_last]

theorem computed (w r k a b modulus c d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (n:ℕ) [NeZero n] [NeZero (r.eval v)] (x y:Cyclic n (r.eval v))
    (fitModulus:n<2^w.eval v) (bounded:∀u<n,∀q<n,∀z<n,u*q+z<2^w.eval v)
    (small:k.eval v<r.eval v)
    (af:a.eval v+w.eval v*r.eval v≤c.eval v) (bf:b.eval v+w.eval v*r.eval v≤c.eval v)
    (nf:modulus.eval v+w.eval v≤c.eval v) (cf:c.eval v+w.eval v≤d.eval v)
    (xb:Rep (w.eval v) (r.eval v) m (a.eval v) x) (yb:Rep (w.eval v) (r.eval v) m (b.eval v) y)
    (nn:view m (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n []):
    let out:=rows 0 m ((cell w r k a b modulus c d).rows v)
    (∀ i:ℕ,i < d.eval v → (i < c.eval v ∨ c.eval v+w.eval v ≤ i) → out i=m i) ∧
      view out (c.eval v) (w.eval v)=BitStream.low (w.eval v) ((x*y) (k.eval v:ZMod (r.eval v))).val []:=by
  have fits (u:ℕ) (ur:u<r.eval v) (base:ℕ) (fit:base+w.eval v*r.eval v≤c.eval v):
      base+w.eval v*u+w.eval v≤c.eval v:=by
    have h:=Nat.mul_le_mul_left (w.eval v) ur
    rw [Nat.mul_succ] at h
    omega
  have run_:=NativeModularDot.computed w r c modulus d (leftT w a) (rightT w r k b) v m n
    (fun i=>(x (i:ZMod (r.eval v))).val)
    (fun i=>(y (cyclicIndex (r.eval v) (k.eval v) i:ZMod (r.eval v))).val)
    (NeZero.pos n) fitModulus bounded cf nf
    (fun i hi=>by rw [left_value];exact fits i hi _ af)
    (fun i hi=>by rw [right_value];exact fits _ (cyclicIndex_bound _ _ _ small hi) _ bf)
    (fun _ _=>ZMod.val_lt _) (fun _ _=>ZMod.val_lt _)
    (fun i hi=>by rw [left_value];exact xb i hi)
    (fun i hi=>by rw [right_value];exact yb _ (cyclicIndex_bound _ _ _ small hi)) nn
  have answer:=cyclic_mul_value n (r.eval v) x y (k.eval v)
  exact ⟨run_.1,run_.2.trans (by rw [NativeModularDot.prefixSum,←answer])⟩

end Paper7.NativeCyclicMachine
#print axioms Paper7.NativeCyclicMachine.computed

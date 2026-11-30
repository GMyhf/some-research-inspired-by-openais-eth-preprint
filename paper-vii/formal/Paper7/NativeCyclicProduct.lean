import Paper7.NativeCyclicCell

namespace Paper7.NativeCyclicMachine
open NativeAKS NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def workT (w r dst:Term h):Term h:=dst.plus (w.times r)
def row (w r a b modulus dst:Term h):Family (h+1):=
  cell w.up r.up (.var (Fin.last h)) a.up b.up modulus.up
    (dst.up.plus (w.up.times (.var (Fin.last h)))) (workT w r dst).up
def product (w r a b modulus dst:Term h):Family h:=.each r (row w r a b modulus dst)
def rows_ (w r a b modulus dst:Term h) (v:Fin h→ℕ) (j:ℕ):List Row:=
  (List.range j).flatMap (fun i=>(row w r a b modulus dst).rows (extend v i))

theorem kept (w r:ℕ) {n:ℕ} (m m':ℤ→Bool) (cap a:ℕ) (x:Cyclic n r)
    (old:∀i:ℕ,i<cap → m' i=m i) (fit:a+w*r≤cap) (raw:Rep w r m a x):Rep w r m' a x:=by
  intro i hi
  apply (below_view m m' cap _ _ old ?_).trans (raw i hi)
  have h:=Nat.mul_le_mul_left w hi
  rw [Nat.mul_succ] at h
  omega

theorem iterated_product (w r a b modulus dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (n:ℕ) [NeZero n] [NeZero (r.eval v)] (x y:Cyclic n (r.eval v))
    (fitModulus:n<2^w.eval v) (bounded:∀u<n,∀q<n,∀z<n,u*q+z<2^w.eval v)
    (af:a.eval v+w.eval v*r.eval v≤dst.eval v) (bf:b.eval v+w.eval v*r.eval v≤dst.eval v)
    (nf:modulus.eval v+w.eval v≤dst.eval v)
    (xb:Rep (w.eval v) (r.eval v) m (a.eval v) x) (yb:Rep (w.eval v) (r.eval v) m (b.eval v) y)
    (nn:view m (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n []) (j:ℕ) (within:j≤r.eval v):
    let out:=rows 0 m (rows_ w r a b modulus dst v j)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      ∀i<j,view out (dst.eval v+w.eval v*i) (w.eval v)=BitStream.low (w.eval v) ((x*y) (i:ZMod (r.eval v))).val []:=by
  induction j with
  | zero=>exact ⟨fun _ _=>rfl,by intro i hi;omega⟩
  | succ j ih=>
    have previous:=ih (by omega)
    let now:=rows 0 m (rows_ w r a b modulus dst v j)
    have jt:j<r.eval v:=by omega
    have xnow:=kept _ _ m now (dst.eval v) _ x previous.1 af xb
    have ynow:=kept _ _ m now (dst.eval v) _ y previous.1 bf yb
    have nnow:view now (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n []:=
      (below_view m now (dst.eval v) _ _ previous.1 nf).trans nn
    have fit:dst.eval v+w.eval v*j+w.eval v≤(workT w r dst).eval v:=by
      have h:=Nat.mul_le_mul_left (w.eval v) jt
      rw [Nat.mul_succ] at h
      simp only [workT,Term.plus,Term.eval,Bin.eval,Term.times_value]
      omega
    have run_:=computed w.up r.up (.var (Fin.last h)) a.up b.up modulus.up
      (dst.up.plus (w.up.times (.var (Fin.last h)))) (workT w r dst).up (extend v j) now
    repeat rw [Term.lifted] at run_
    simp only [Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,extend,Fin.lastCases_last] at run_
    have hit:=run_ n x y fitModulus bounded jt (by omega) (by omega) (by omega) fit xnow ynow nnow
    have split:rows_ w r a b modulus dst v (j+1)=rows_ w r a b modulus dst v j++
        (row w r a b modulus dst).rows (extend v j):=by
      simp only [rows_,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [split,rows_append]
    refine ⟨fun i hi=>(hit.1 i (by omega) (Or.inl (by omega))).trans (previous.1 i hi),?_⟩
    intro i hi
    by_cases eq_:i=j
    · subst i;exact hit.2
    · have low:i<j:=by omega
      have below:dst.eval v+w.eval v*i+w.eval v≤dst.eval v+w.eval v*j:=by
        have h:=Nat.mul_le_mul_left (w.eval v) low
        rw [Nat.mul_succ] at h
        omega
      exact (below_view now _ (dst.eval v+w.eval v*j) _ _
        (fun z hz=>hit.1 z (by omega) (Or.inl hz)) below).trans (previous.2 i low)

theorem multiplied (w r a b modulus dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (n:ℕ) [NeZero n] [NeZero (r.eval v)] (x y:Cyclic n (r.eval v))
    (fitModulus:n<2^w.eval v) (bounded:∀u<n,∀q<n,∀z<n,u*q+z<2^w.eval v)
    (af:a.eval v+w.eval v*r.eval v≤dst.eval v) (bf:b.eval v+w.eval v*r.eval v≤dst.eval v)
    (nf:modulus.eval v+w.eval v≤dst.eval v)
    (xb:Rep (w.eval v) (r.eval v) m (a.eval v) x) (yb:Rep (w.eval v) (r.eval v) m (b.eval v) y)
    (nn:view m (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n []):
    let out:=rows 0 m ((product w r a b modulus dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧ Rep (w.eval v) (r.eval v) out (dst.eval v) (x*y):=
  iterated_product w r a b modulus dst v m n x y fitModulus bounded af bf nf xb yb nn (r.eval v) le_rfl

end Paper7.NativeCyclicMachine
#print axioms Paper7.NativeCyclicMachine.multiplied

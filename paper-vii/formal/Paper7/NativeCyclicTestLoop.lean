import Paper7.NativeCyclicTest

namespace Paper7.NativeCyclicMachine
open NativeAKS NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def testWork (dst:Term h):Term h:=dst.plus (.constant 1)
def testBody (w r modulus flag dst len:Term h):Family (h+1):=
  .seq (testProgram w.up r.up (.var (Fin.last h)) modulus.up flag.up (testWork dst.up) len.up)
    (gateTemplate dst.up (testResult w.up r.up (testWork dst.up) len.up) dst.up (· && ·))
def allTests (w r modulus flag dst len:Term h):Family h:=
  .seq (gateTemplate (.constant 0) (.constant 0) dst (fun _ _=>true))
    (.each r (testBody w r modulus flag dst len))
def testRows (w r modulus flag dst len:Term h) (v:Fin h→ℕ) (j:ℕ):List Row:=
  (List.range j).flatMap (fun i=>(testBody w r modulus flag dst len).rows (extend v i))

theorem tests_iterated (w r modulus flag dst len:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (n:ℕ) (rlarge:1<r.eval v) (nr:r.eval v<n) (positive:0<w.eval v)
    (rn:¬r.eval v∣n) (fitModulus:n<2^w.eval v)
    (bounded:∀u<n,∀q<n,∀z<n,u*q+z<2^w.eval v)
    (fitExponent:n<2^len.eval v) (nf:modulus.eval v+w.eval v≤dst.eval v)
    (ff:flag.eval v+len.eval v≤dst.eval v)
    (nn:view m (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n [])
    (exponent:view m (flag.eval v) (len.eval v)=(BitStream.low (len.eval v) n []).reverse)
    (initial:m (dst.eval v)=true) (j:ℕ) (within:j≤r.eval v):
    let out:=rows 0 m (testRows w r modulus flag dst len v j)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      out (dst.eval v)=(by classical exact decide (∀a<j,
        (cyclicLinear n (r.eval v) a)^n=(generator n (r.eval v))^n+(a:Cyclic n (r.eval v))):Bool):=by
  classical
  induction j with
  | zero=>
    simp only [testRows,List.range_zero,List.flatMap_nil,rows,not_lt_zero',IsEmpty.forall_iff,implies_true,decide_true]
    exact ⟨trivial,initial⟩
  | succ j ih=>
    have previous:=ih (by omega)
    let now:=rows 0 m (testRows w r modulus flag dst len v j)
    have nnNow:view now (modulus.eval v) (w.eval v)=BitStream.low (w.eval v) n []:=
      (below_view m now (dst.eval v) _ _ previous.1 nf).trans nn
    have expNow:view now (flag.eval v) (len.eval v)=(BitStream.low (len.eval v) n []).reverse:=
      (below_view m now (dst.eval v) _ _ previous.1 ff).trans exponent
    have run_:=tested w.up r.up (.var (Fin.last h)) modulus.up flag.up (testWork dst.up) len.up (extend v j) now
    repeat rw [Term.lifted] at run_
    simp only [testWork,Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last] at run_
    have hit:=run_ n (by omega) rlarge positive (by omega) rn fitModulus bounded fitExponent
      (by omega) (by omega) nnNow expNow
    let mid:=rows 0 now ((testProgram w.up r.up (.var (Fin.last h)) modulus.up flag.up (testWork dst.up) len.up).rows (extend v j))
    have acc:mid (dst.eval v)=now (dst.eval v):=hit.1 _ (by omega)
    have split:testRows w r modulus flag dst len v (j+1)=testRows w r modulus flag dst len v j++
        (testBody w r modulus flag dst len).rows (extend v j):=by
      simp only [testRows,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [split,rows_append]
    simp only [testBody,Family.rows,rows_append,gateTemplate,Term.lifted,rows]
    constructor
    · intro i hi
      change writeRow 0 mid (gate (dst.eval v) ((testResult w.up r.up (testWork dst.up) len.up).eval (extend v j)) (dst.eval v) (· && ·)) i=m i
      rw [gate_value,if_neg (by omega:(i:ℤ)≠dst.eval v)]
      exact (hit.1 i (by omega)).trans (previous.1 i hi)
    · change writeRow 0 mid (gate (dst.eval v) ((testResult w.up r.up (testWork dst.up) len.up).eval (extend v j)) (dst.eval v) (· && ·)) (dst.eval v)=_
      rw [gate_value,if_pos rfl]
      have prev:now (dst.eval v)=decide (∀a<j,
        (cyclicLinear n (r.eval v) a)^n=(generator n (r.eval v))^n+(a:Cyclic n (r.eval v))):=previous.2
      have bit:mid ((testResult w.up r.up (testWork dst.up) len.up).eval (extend v j))=
        decide ((cyclicLinear n (r.eval v) j)^n=(generator n (r.eval v))^n+(j:Cyclic n (r.eval v))):=hit.2
      rw [acc,prev,bit]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · rintro ⟨before,last⟩ a ha
        by_cases eq_:a=j
        · exact eq_ ▸ last
        · exact before a (by omega)
      · intro all_
        exact ⟨fun a ha=>all_ a (by omega),all_ j (by omega)⟩

end Paper7.NativeCyclicMachine
#print axioms Paper7.NativeCyclicMachine.tests_iterated

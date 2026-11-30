import Paper7.NativeRadixEvaluate

namespace Paper7.NativeRadixEvaluate
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  CircuitLanguages.Preparation NativeComplexity.IntegerWeightCode

theorem computed (b w data N d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (c:ℕ→ℤ)
    (fit:data.eval v+w.eval v*N.eval v≤d.eval v)
    (raw:∀j<N.eval v,view m (data.eval v+w.eval v*j) (w.eval v)=encode (w.eval v) (c j:Word (w.eval v))):
    let out:=rows 0 m ((program b w data N d).rows v)
    view out ((answer w d).eval v) (w.eval v)=encode (w.eval v)
      (evalDigits ((2^b.eval v:ℕ):ℤ) ((List.range (N.eval v)).map c):Word (w.eval v)) ∧
      ∀j:ℕ,j<d.eval v → out j=m j:=by
  let now:=rows 0 m ((prepare b w d).rows v)
  have prepared_:=prepared b w d v m
  have clow:d.eval v≤(coefficient w d).eval v:=by
    simp only [coefficient,negativeBase,flag,PermissionGaussianNegate.oT,PermissionGaussianNegate.mT,
      Term.plus,Term.eval,Bin.eval,Term.times_value]
    omega
  have aloc:(answer w d).eval v=(coefficient w d).eval v+w.eval v:=rfl
  have cols:∀j<N.eval v,view now (data.eval v+w.eval v*j) (w.eval v)=encode (w.eval v) (c j:Word (w.eval v)):=by
    intro j hj
    apply (below_view m now (d.eval v) _ _ prepared_.2 ?_).trans (raw j hj)
    have h:=Nat.mul_le_mul_left (w.eval v) hj
    rw [Nat.mul_succ] at h
    omega
  have first:∀j:Fin (0+1),view now ((coefficient w d).eval v+w.eval v*j.val) (w.eval v)=
      encode (w.eval v) (-((2^b.eval v:ℕ):ℤ):Word (w.eval v)):=by
    intro j
    have jz:j.val=0:=by have:=j.isLt;omega
    simpa only [jz,Nat.mul_zero,Nat.add_zero] using prepared_.1
  have run_:=NativeMonicHorner.program_computed w (.constant 0) (coefficient w d) (answer w d) data N v now
    (fun _:Fin 1=>-((2^b.eval v:ℕ):ℤ)) c
    (by change (coefficient w d).eval v+w.eval v*(0+1)≤_;rw [aloc,Nat.mul_one])
    (by omega) (fun j=>by simpa only [Int.cast_neg,Int.cast_natCast] using first j) cols
  have result:=run_.2 0
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero,linear_modulus] at result
  simp only [program,Family.rows,rows_append]
  exact ⟨result,fun j hj=>(run_.1 j (by omega)).trans (prepared_.2 j hj)⟩

end Paper7.NativeRadixEvaluate
#print axioms Paper7.NativeRadixEvaluate.computed

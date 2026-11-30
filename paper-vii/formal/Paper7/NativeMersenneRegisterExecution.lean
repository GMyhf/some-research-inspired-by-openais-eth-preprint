import Paper7.NativeMersenneRegisterProgram

/-! Executes each original arithmetic program on the same real
Boolean memory, including public loops and both chart branches. -/
noncomputable section
namespace Paper7.NativeMersenne.Machine
open FinitePrecision NativeBinary NativeCauchy PermissionJetRingRegisters PermissionJetProductCell Polynomial
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open scoped Polynomial

theorem execution (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (P:Dims) (ed:P.e=n+1) (fit:Geometry P.w P.ell (n+1) P.base P.table)
    {p:ℕ} (C T:Word p) (period:P.L=2^p) (center:P.center=C.val) (chart:P.t=T.val)
    (F:Script k):∀(S:Slots k) (v:Fin k→ℕ),S.at_ v=P → F.valid p T.val v →
    ∀(mem:ℤ→Bool) (r:Reg→AlgebraWord f P.w P.ell),View f hm degree P.w P.ell P.base P.table mem (tracked r) →
    View f hm degree P.w P.ell P.base P.table (rows 0 mem ((F.code S).rows v)) (tracked (F.eval C T v r)):=by
  induction F with
  | arith op x y d=>
    rintro S v rfl _ m r old
    simp only [Script.code,Script.eval,tracked_update]
    exact calculated S v f hm degree ed fit old op x y d (fetch r x) (fetch r y) (read_tracked r x) (read_tracked r y)
  | probe o d=>
    rintro S v rfl ok m r old
    have small:(o.eval v)<2^p:=ok
    have h:(o.eval v)=(o.eval v:Word p).val:=(ZMod.val_natCast_of_lt small).symm
    simp only [Script.code,Script.eval,tracked_update]
    exact sampled S v f hm degree ed fit old o d C T _ period center chart h
  | mode o b d=>
    rintro S v rfl ⟨ok,other⟩ m r old
    have h:(o.eval v)=(o.eval v:Word p).val:=(ZMod.val_natCast_of_lt ok).symm
    have diff:T≠(o.eval v:Word p):=fun eq_=>other ((congrArg ZMod.val eq_).trans h.symm)
    simp only [Script.code,Script.eval,tracked_update]
    exact moded S v f hm degree ed fit old o d C T _ period center chart h b diff
  | seq a b iha ihb=>
    rintro S v pos ⟨ca,cb⟩ m r old
    simp only [Script.code,Family.rows,rows_append,Script.eval]
    exact ihb S v pos cb _ _ (iha S v pos ca m r old)
  | each N body ih=>
    intro S v same safe m r old
    apply sequence (I:=fun m r=>View f hm degree P.w P.ell P.base P.table m (tracked r))
      (fun j=>(body.code S.up).rows (extend v j)) (fun j=>body.eval C T (extend v j)) _ _ _ old
    intro j mem
    exact ih S.up (extend v j) ((lifted S v j).trans same) (safe j (List.mem_range.mp mem))
  | branch x y a b iha ihb=>
    intro S v same safe m r old
    by_cases equal:x.eval v=y.eval v
    · simp only [Script.valid,equal,if_true] at safe
      simpa only [Script.code,Family.rows,Script.eval,equal,if_true] using iha S v same safe m r old
    · simp only [Script.valid,equal,if_false] at safe
      simpa only [Script.code,Family.rows,Script.eval,equal,if_false] using ihb S v same safe m r old

end Paper7.NativeMersenne.Machine
#print axioms Paper7.NativeMersenne.Machine.execution

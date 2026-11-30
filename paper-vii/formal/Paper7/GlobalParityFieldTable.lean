import Paper7.GlobalParityFieldStepMachine

/-! The entire public multiplication table is built from numeric
parameters by a chronological fixed four-counter program. Even and odd
candidate planes are filled; the algorithm discovers each halving by
a real bounded scan. -/
namespace Paper7.GlobalParityFieldMachine
open GlobalParityFieldPlanes PermissionModulusPredicate PermissionModulusTest PermissionExposedGrid4
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree
open CircuitLanguages.Preparation.ResidueVerdict
def tableRef (m:ℤ→Bool) (B M:ℕ) (i:ℤ):Bool:=if i.toNat<B then m i else
  let j:=i.toNat-B;let a:=j/M;let b:=a/M
  plane (b/M) (b%M) (a%M) (j%M)
theorem before (m:ℤ→Bool) (B M:ℕ):agree B m (tableRef m B M):=by intro i hi;simp only [tableRef,Int.toNat_natCast,if_pos hi]
theorem decoded (m:ℤ→Bool) (B M t x y z:ℕ) (hx:x<M) (hy:y<M) (hz:z<M):
    tableRef m B M (PermissionExposedGrid4.index B M M M t x y z:ℕ)=plane t x y z:=by
  have value_:PermissionExposedGrid4.index B M M M t x y z=B+(z+M*(y+M*(x+M*t))):=by unfold PermissionExposedGrid4.index;ring
  have positive:0<M:=by omega
  have rem_ (a p:ℕ) (ha:a<M):(a+M*p)%M=a:=by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  have div_ (a p:ℕ) (ha:a<M):(a+M*p)/M=p:=by rw [Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt ha,Nat.zero_add]
  rw [value_];unfold tableRef
  simp only [Int.toNat_natCast,show ¬B+(z+M*(y+M*(x+M*t)))<B by omega,if_false,Nat.add_sub_cancel_left,
    div_ z _ hz,div_ y _ hy,div_ x _ hx,rem_ z _ hz,rem_ y _ hy,rem_ x _ hx]
theorem last_bound (M x y z:ℕ) (a:x<M) (b:y<M) (c:z<M):x*(M*M)+y*M+z<M*(M*M):=by
  have p:=Nat.mul_le_mul_right M b
  have q:=Nat.mul_le_mul_right (M*M) a
  rw [Nat.succ_mul] at p q;omega
theorem earlier (m:ℤ→Bool) (B M a t x y z:ℕ) (lt:a<t):Below B M a (PermissionExposedGrid4.index B M M M t x y z) (plane a) (tableRef m B M):=by
  intro i hi j hj k hk
  refine ⟨?_,decoded _ _ _ _ _ _ _ hi hj hk⟩
  have h:=last_bound M i j k hi hj hk
  have q:=Nat.mul_le_mul_right (M*(M*M)) lt;rw [Nat.succ_mul] at q
  unfold PermissionExposedGrid4.index;omega
def base_ (X Y Z:Term k):Test k:=.branch X (.constant 0) (.branch Y (.constant 0)
  (.branch Z (.constant 0) (.fixed true) (.fixed false)) (.fixed false)) (.fixed false)
def rowTest (B M T X Y Z:Term k):Test k:=
  .branch T (.constant 0) (.fixed false) (.branch T (.constant 1) (base_ X Y Z)
    (.sweep T (·||·) false (.branch ((Term.constant 2).times PermissionModulusTest.index) T.up
      (doubling B.up M.up PermissionModulusTest.index X.up Y.up Z.up) (.fixed false))))
theorem scan_value (t x y z:ℕ) (two:2≤t):
    PermissionModulusFold.fold (·||·) false (fun h=>if 2*h=t then GlobalParityFieldPlanes.step h (plane h) x y z else false) t=
      plane t x y z:=by
  apply Bool.eq_iff_iff.mpr;rw [PermissionModulusFold.some_]
  obtain ⟨r,rfl⟩:∃r,t=r+2:=⟨t-2,by omega⟩
  rw [plane];by_cases even:(r+2)%2=0
  · rw [if_pos even];constructor
    · rintro ⟨h,_,val⟩;split at val
      · next eq=>rw [show (r+2)/2=h by omega];exact val
      · contradiction
    · intro v;refine ⟨(r+2)/2,by omega,?_⟩;rwa [if_pos (by omega)]
  · rw [if_neg even];simp only [Bool.false_eq_true,iff_false,not_exists,not_and];intro h _;rw [if_neg (by omega)];decide
theorem row_correct (B M T X Y Z:Term k) (v:Fin k→ℕ) (N:ℕ) (raw:ℤ→Bool)
    (mem:∀h<T.eval v,Below (B.eval v) (M.eval v) h N (plane h) raw)
    (room:T.eval v≤M.eval v) (hx:X.eval v<M.eval v) (hy:Y.eval v<M.eval v) (hz:Z.eval v<M.eval v):
    Correct (rowTest B M T X Y Z) v N raw (plane (T.eval v) (X.eval v) (Y.eval v) (Z.eval v)):=by
  unfold rowTest;apply PermissionModulusTest.branch
  · intro t;change T.eval v=0 at t;rw [t,plane];exact yes _ _ _ _
  · intro t0;change T.eval v≠0 at t0;apply PermissionModulusTest.branch
    · intro t;change T.eval v=1 at t;rw [t,plane]
      by_cases x:X.eval v=0 <;>by_cases y:Y.eval v=0 <;>by_cases z:Z.eval v=0 <;>simp [base_,base,Correct,Test.safe,Test.value,Term.eval,x,y,z]
    · intro t1;change T.eval v≠1 at t1;rw [←scan_value _ _ _ _ (by omega)]
      apply PermissionModulusTest.sweep;intro h hlt;apply PermissionModulusTest.branch
      · intro e;have eq:2*h=T.eval v:=by
          change 2*PermissionModulusTest.index.eval (extend v h) = T.up.eval (extend v h) at e
          rwa [idx,Term.lifted] at e
        rw [if_pos eq]
        simpa only [Term.lifted,idx] using doubled B.up M.up PermissionModulusTest.index X.up Y.up Z.up
          (extend v h) N raw (plane h) (by simpa only [Term.lifted,idx] using mem h hlt)
          (by simpa only [Term.lifted,idx] using (show 0<h ∧ h≤M.eval v by omega))
          (by simpa only [Term.lifted] using hx) (by simpa only [Term.lifted] using hy) (by simpa only [Term.lifted] using hz)
      · intro e;have ne:2*h≠T.eval v:=by
          change 2*PermissionModulusTest.index.eval (extend v h) ≠ T.up.eval (extend v h) at e
          rwa [idx,Term.lifted] at e
        rw [if_neg ne];exact yes _ _ _ _
def geometry (B M:Term k):Grid k:=⟨B,M.plus (.constant 1),M,M,M⟩
def circuit (B M:Term k):Family k:=GlobalParityPhysicalPlane.program (geometry B M)
  (rowTest (lift4 B) (lift4 M) (timeT k) (levelT k) (colT k) (lastT k))
theorem constructed (B M:Term k) (v:Fin k→ℕ) (m:ℤ→Bool):
    let out:=rows 0 m ((circuit B M).rows v)
    agree (GlobalParityPhysicalPlane.cost (geometry B M) v) out (tableRef m (B.eval v) (M.eval v)):=by
  apply GlobalParityPhysicalPlane.all_ _ _ _ _ _ (before m (B.eval v) (M.eval v))
  intro t ht x hx y hy z hz;let u:=env v t x y z
  obtain ⟨a,b,c,d⟩:=selection v t x y z
  change t<M.eval v+1 at ht;change x<M.eval v at hx;change y<M.eval v at hy;change z<M.eval v at hz
  dsimp only;rw [destination];change Correct _ u (PermissionExposedGrid4.index (B.eval v) (M.eval v) (M.eval v) (M.eval v) t x y z) _ _
  simp only [geometry] at *
  rw [decoded _ _ _ _ _ _ _ hx hy hz]
  have one:=row_correct (lift4 B) (lift4 M) (timeT k) (levelT k) (colT k) (lastT k)
    (env v t x y z) (PermissionExposedGrid4.index (B.eval v) (M.eval v) (M.eval v) (M.eval v) t x y z)
    (tableRef m (B.eval v) (M.eval v))
    (fun h hlt=>by rw [lifted,lifted];rw [a] at hlt;exact earlier m _ _ h t x y z hlt)
    (by rw [lifted,a];omega) (by rw [lifted,b];exact hx) (by rw [lifted,c];exact hy) (by rw [lifted,d];exact hz)
  rw [a,b,c,d] at one;exact one
#print axioms constructed
end Paper7.GlobalParityFieldMachine

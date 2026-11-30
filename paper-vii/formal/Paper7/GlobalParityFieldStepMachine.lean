import Paper7.GlobalParityPhysicalPlane
import Paper7.GlobalParityFieldPlanes

/-! Fixed RAM code for one doubling of the binary field tower. It
reads the actual earlier multiplication plane, and the mixed low
coefficient is computed by a bounded XOR over its actual entries. -/
namespace Paper7.GlobalParityFieldMachine
open GlobalParityFieldPlanes PermissionModulusPredicate PermissionModulusTest PermissionExposedGrid4
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
def seek (B M H X Y Z:Term k):Test k:=.word (addr B M M M H X Y Z)
def Below (B M H bound:ℕ) (old:Plane) (raw:ℤ→Bool):Prop:=
  ∀x<M,∀y<M,∀z<M,index B M M M H x y z<bound ∧ raw (index B M M M H x y z:ℕ)=old x y z
theorem fetched (B M H X Y Z:Term k) (v:Fin k→ℕ) (N:ℕ) (raw:ℤ→Bool) (old:Plane)
    (mem:Below (B.eval v) (M.eval v) (H.eval v) N old raw)
    (x:X.eval v<M.eval v) (y:Y.eval v<M.eval v) (z:Z.eval v<M.eval v):
    Correct (seek B M H X Y Z) v N raw (old (X.eval v) (Y.eval v) (Z.eval v)):=by
  simpa only [Correct,seek,Test.safe,Test.value,evaluate] using mem _ x _ y _ z
def lower (X H:Term k) (p q:Test k):Test k:=.branch ((X.plus (.constant 1)).minus H) (.constant 0) p q
theorem split_at (X H:Term k) (v:Fin k→ℕ) (N:ℕ) (raw:ℤ→Bool) (p q:Test k) (c:Bool)
    (lt:X.eval v<H.eval v→Correct p v N raw c) (ge:H.eval v≤X.eval v→Correct q v N raw c):
    Correct (lower X H p q) v N raw c:=by
  apply PermissionModulusTest.branch
  · intro h;apply lt;change X.eval v+1-H.eval v=0 at h;omega
  · intro h;apply ge;change X.eval v+1-H.eval v≠0 at h;omega
def dot (B M H X Y Z:Term k):Test k:=.sweep H Bool.xor false
  (.binary (·&&·) (seek B.up M.up H.up X.up Y.up PermissionModulusTest.index)
    (seek B.up M.up H.up (H.up.minus (.constant 1)) PermissionModulusTest.index Z.up))
theorem dotted (B M H X Y Z:Term k) (v:Fin k→ℕ) (N:ℕ) (raw:ℤ→Bool) (old:Plane)
    (mem:Below (B.eval v) (M.eval v) (H.eval v) N old raw) (hm:0<H.eval v ∧ H.eval v≤M.eval v)
    (x:X.eval v<M.eval v) (y:Y.eval v<M.eval v) (z:Z.eval v<M.eval v):
    Correct (dot B M H X Y Z) v N raw (PermissionModulusFold.fold Bool.xor false (fun j=>old (X.eval v) (Y.eval v) j&&old (H.eval v-1) j (Z.eval v)) (H.eval v)):=by
  apply PermissionModulusTest.sweep;intro j hj;apply PermissionModulusTest.pair
  · simpa only [Term.lifted,idx] using fetched B.up M.up H.up X.up Y.up PermissionModulusTest.index (extend v j) N raw old
      (by simpa only [Term.lifted] using mem) (by simpa only [Term.lifted] using x) (by simpa only [Term.lifted] using y)
      (by simpa only [Term.lifted,idx] using hj.trans_le hm.2)
  · have dm:H.eval v-1<M.eval v:=by omega
    have a:((H.up.minus (.constant 1)).eval (extend v j))=H.eval v-1:=by change H.up.eval (extend v j)-1=_;rw [Term.lifted]
    simpa only [Term.lifted,idx,a] using fetched B.up M.up H.up (H.up.minus (.constant 1)) PermissionModulusTest.index Z.up
      (extend v j) N raw old (by simpa only [Term.lifted] using mem)
      (by simpa only [Term.lifted,a] using dm) (by simpa only [Term.lifted,idx] using hj.trans_le hm.2)
      (by simpa only [Term.lifted] using z)
def doubling (B M H X Y Z:Term k):Test k:=
  let read:=seek B M H;let off:=Test.fixed false
  let x:=X.minus H;let y:=Y.minus H;let z:=Z.minus H
  lower X H (lower Y H (lower Z H (read X Y Z) off) (lower Z H off (read X y z)))
    (lower Y H (lower Z H off (read x Y z)) (lower Z H (dot B M H x y Z) (read x y z)))
theorem doubled (B M H X Y Z:Term k) (v:Fin k→ℕ) (N:ℕ) (raw:ℤ→Bool) (old:Plane)
    (mem:Below (B.eval v) (M.eval v) (H.eval v) N old raw) (hm:0<H.eval v ∧ H.eval v≤M.eval v)
    (x:X.eval v<M.eval v) (y:Y.eval v<M.eval v) (z:Z.eval v<M.eval v):
    Correct (doubling B M H X Y Z) v N raw (GlobalParityFieldPlanes.step (H.eval v) old (X.eval v) (Y.eval v) (Z.eval v)):=by
  unfold doubling;apply split_at <;>intro a <;>apply split_at <;>intro b <;>apply split_at <;>intro c
  all_goals simp only [GlobalParityFieldPlanes.step,low_,a,b,c,not_lt.mpr,if_false,if_true]
  all_goals first
    | exact yes _ _ _ _
    | apply fetched <;>first | exact mem | exact x | exact y | exact z | (change _-_<_ ;omega)
    | apply dotted <;>first | exact mem | exact hm | exact z | (change _-_<_ ;omega)
#print axioms doubled
end Paper7.GlobalParityFieldMachine

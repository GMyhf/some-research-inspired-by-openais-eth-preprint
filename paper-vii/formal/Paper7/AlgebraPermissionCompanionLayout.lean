import Paper7.AlgebraPermissionCompanionCell
import Paper7.AlgebraPermissionCompanion
import Paper7.AlgebraPermissionCoordinateInput

/-! Fixed storage and transfer rows for every monomial coefficient.
The previous row's last cell stores the actual companion pivot. -/
namespace Paper7.PermissionCompanionLayout
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision PermissionCompanionCell
open scoped BigOperators
def base (w z t:ℕ):=z+w+gap w*t
def output (w z t:ℕ):=result w (base w z t)
def seedRows (w z d:ℕ) (one:Bool):=addRows w z z (result w d) (result w d+w+4) one

theorem seed (w z d:ℕ) (one:Bool) (m:ℤ→Bool) (safe:z+w≤d) (zero:view m z w=encode w 0):
    (∀j:ℕ,j<d → rows 0 m (seedRows w z d one) j=m j) ∧
    view (rows 0 m (seedRows w z d one)) (result w d) w=encode w (if one then 1 else 0):=by
  have lo:= (room w d).2.1
  have fit:result w d+w≤result w d+w+4:=by omega
  have zero':view m z w=BitStream.low w 0 []:=by simpa [encode] using zero
  have out:=add_value w z z (result w d) (result w d+w+4) 0 0 m one (safe.trans lo) (safe.trans lo) fit zero' zero'
  refine ⟨fun j hj=>add_old w z z _ _ m one (safe.trans lo) (safe.trans lo) fit j (hj.trans_le lo),?_⟩
  change view (rows 0 m (addRows ..)) _ w=_
  rw [out];cases one
  · simpa [BitStream.digit] using (encode_cast w 0).symm
  · simpa [BitStream.digit] using (encode_cast w 1).symm

theorem room_before (w z a t:ℕ) (h:a<t):output w z a+w≤base w z t:=by
  have room_:=(room w (base w z a)).2.2
  have reach:base w z a+gap w≤base w z t:=by
    dsimp only [base];have b:=Nat.mul_le_mul_left (gap w) h;rw [Nat.mul_succ] at b;omega
  exact room_.trans reach

def stage (w n u z r k:ℕ):List Row:=
  let e:=n+1;let d:=base w z (r*e+k)
  if r=0 then seedRows w z d (decide (k=0)) else
    runCell w (output w z ((r-1)*e+n)) (u+w*k)
      (if k=0 then z else output w z ((r-1)*e+(k-1))) d

def indexed (w n u z t:ℕ):=stage w n u z (t/(n+1)) (t%(n+1))
def states (w n u z count:ℕ):=zeroRows w z++(List.range count).flatMap (indexed w n u z)
theorem at_ (w n u z r k:ℕ) (hk:k<n+1):indexed w n u z (r*(n+1)+k)=stage w n u z r k:=by
  dsimp only [indexed];rw [(PermissionCoordinateInput.digits r k _ hk).1,(PermissionCoordinateInput.digits r k _ hk).2]

def stateWord {w n:ℕ} (c:Fin (n+1)→Word w) (t:ℕ):Word w:=PermissionCompanion.power c (t/(n+1)) ⟨t%(n+1),Nat.mod_lt _ (by omega)⟩

theorem old_pos (n r k:ℕ) (hr:0<r) (hk:k<n+1): (r-1)*(n+1)+n<r*(n+1)+k ∧
    (r-1)*(n+1)+(k-1)<r*(n+1)+k:=by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:r≠0)
  rw [Nat.succ_sub_one,Nat.succ_mul];omega

#print axioms seed
#print axioms room_before
end Paper7.PermissionCompanionLayout

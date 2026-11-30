import Paper7.AlgebraPermissionCompanionPrint
import Paper7.AlgebraPermissionCompanionScatter

/-! Enumerate every structure word already computed from the original
defining polynomial, then copy it into its required lexicographic slot.
The coefficients are safe to overwrite only after all powers are done. -/
namespace Paper7.PermissionCompanionTable
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision
  PermissionCompanionCell PermissionCompanionLayout PermissionCompanionStates PermissionCoordinateGrid

def pick (w n z t:ℕ):ℕ:=
  let e:=n+1
  output w z (((t/e/e+(t/e)%e)*e)+t%e)
def tableRows (w n u z:ℕ):List Row:=
  let e:=n+1
  states w n u z ((2*e)*e)++PermissionCompanionScatter.copy w u (e*e*e) (pick w n z)

theorem pick_at (w n z i j k:ℕ) (hj:j<n+1) (hk:k<n+1):
    pick w n z ((i*(n+1)+j)*(n+1)+k)=output w z ((i+j)*(n+1)+k):=by
  dsimp only [pick];rw [(PermissionCoordinateInput.digits _ _ _ hk).1,(PermissionCoordinateInput.digits _ _ _ hk).2,
    (PermissionCoordinateInput.digits _ _ _ hj).1,(PermissionCoordinateInput.digits _ _ _ hj).2]

theorem powers {n w:ℕ} (u z:ℕ) (c:Fin (n+1)→Word w) (m:ℤ→Bool)
    (fits:u+w*(n+1)≤z) (raw:∀i:Fin (n+1),view m (u+w*i.val) w=encode w (c i)):
    let e:=n+1;let m':=rows 0 m (states w n u z ((2*e)*e))
    (∀j:ℕ,j<z → m' j=m j) ∧ ∀i j k:Fin e,
      view m' (output w z ((i.val+j.val)*e+k.val)) w=encode w (PermissionCompanion.power c (i.val+j.val) k):=by
  let e:=n+1
  let first_:=rows 0 m (zeroRows w z)
  have old:∀s:ℕ,s<z → first_ s=m s:=map_old w _ _ _ _ m
  have input:∀i:Fin e,view first_ (u+w*i.val) w=encode w (c i):=by
    intro i;apply (below_view m first_ z _ w old ?_).trans (raw i)
    have x:=Nat.mul_le_mul_left w i.isLt
    rw [Nat.mul_succ] at x;have y:u+w*e≤z:=fits;omega
  have run_:=sweep c u z ((2*e)*e) first_ fits input (zero_word w z m)
  dsimp only;simp only [states,rows_append];constructor
  · intro j hj;exact (run_.1 j (by omega)).trans (old j hj)
  · intro i j k
    have max_:i.val+j.val<2*e:=by have a:=i.isLt;have b:=j.isLt;omega
    exact (run_.2 _ (address_lt _ _ _ _ max_ k.isLt)).trans (congrArg (encode w) (state_at c _ _ k.isLt))

theorem produced {n w:ℕ} (u z:ℕ) (c:Fin (n+1)→Word w) (m:ℤ→Bool)
    (fits:u+w*(n+1)≤z) (room_:u+w*((n+1)*(n+1)*(n+1))≤z)
    (raw:∀i:Fin (n+1),view m (u+w*i.val) w=encode w (c i)):
    let e:=n+1;let m':=rows 0 m (tableRows w n u z)
    (∀j:ℕ,j<u → m' j=m j) ∧ ∀i j k:Fin e,
      view m' (u+w*((i.val*e+j.val)*e+k.val)) w=encode w (PermissionCompanion.power c (i.val+j.val) k):=by
  let e:=n+1
  let m0:=rows 0 m (states w n u z ((2*e)*e))
  have high:∀t,t<e*e*e → u+w*(e*e*e)≤pick w n z t:=by
    intro t _
    apply room_.trans;apply le_trans _ (room w (base w z _)).2.1
    unfold base;omega
  have done_:=powers u z c m fits raw
  have scatter:=PermissionCompanionScatter.result w u (e*e*e) (pick w n z) m0 high
  dsimp only;simp only [tableRows,rows_append];constructor
  · intro j hj;exact (scatter.1 j (.inl hj)).trans (done_.1 j (by omega))
  · intro i j k
    have xyz:=address_lt _ _ _ _ (address_lt _ _ _ _ i.isLt j.isLt) k.isLt
    have copy:=scatter.2 _ xyz
    rw [pick_at _ _ _ _ _ _ j.isLt k.isLt] at copy;exact copy.trans (done_.2 i j k)

#print axioms powers
#print axioms produced
end Paper7.PermissionCompanionTable

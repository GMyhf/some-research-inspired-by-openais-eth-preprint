import Paper7.NativeJetStore

/-! Frame rules preserve each live growing ring register whenever a
different disjoint register is overwritten by a physical computation. -/
namespace Paper7.NativeJetStore
open NativeBinary FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

theorem keep (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} {m out:ℤ→Bool} {a d cap:ℕ} (x:AlgebraWord f w ell)
    (frame:∀j:ℕ,j≤cap → (j<d ∨ d+size w ell (n+1)≤j) → out j=m j)
    (fit:a+size w ell (n+1)≤cap+1)
    (disj:a+size w ell (n+1)≤d ∨ d+size w ell (n+1)≤a)
    (ax:rep f hm degree m a x):rep f hm degree out a x:=by
  have all_:view out a (size w ell (n+1))=view m a (size w ell (n+1)):=by
    rw [view_ofFn,view_ofFn]
    apply congrArg List.ofFn
    funext i
    exact frame (a+i.val) (by have:=i.isLt;omega) (by have:=i.isLt;omega)
  intro r i hr hi
  have room:w*(r*(n+1)+i)+w≤size w ell (n+1):=by
    simpa only [Nat.zero_add] using after w 0 _ _ (PermissionCoordinateGrid.address_lt _ _ _ _ hr hi)
  exact (subview out m a a _ all_ _ w room).trans (ax r i hr hi)

#print axioms keep
end Paper7.NativeJetStore

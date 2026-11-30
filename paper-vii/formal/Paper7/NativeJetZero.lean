import Paper7.NativeJetMask

/-! Every coordinate of the original zero is physically initialized;
the entire memory outside its chosen bank is retained. -/
namespace Paper7.NativeJetZero
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

theorem initialized (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (w ell a:ℕ) (m:ℤ→Bool):
    let out:=rows 0 m (zeroRows (NativeJetStore.size w ell (n+1)) a)
    (∀j:ℕ,(j<a ∨ a+NativeJetStore.size w ell (n+1)≤j) → out j=m j) ∧
      rep f hm degree out a (0:AlgebraWord f w ell):=by
  let S:=NativeJetStore.size w ell (n+1)
  let out:=rows 0 m (zeroRows S a)
  refine ⟨fun j away=>map_outside S _ _ a _ m j away,?_⟩
  have all_:view out a S=view (fun _=>false) 0 S:=by
    rw [zero_value S a m]
    simp only [view_ofFn,low_digits,Nat.zero_testBit]
  intro r i hr hi
  have room:w*(r*(n+1)+i)+w≤S:=by
    simpa only [Nat.zero_add] using after w 0 _ _ (PermissionCoordinateGrid.address_lt _ _ _ _ hr hi)
  exact (subview out (fun _=>false) a 0 S all_ _ w room).trans
    (NativeJetMask.false_memory f hm degree w ell 0 r i hr hi)

#print axioms initialized
end Paper7.NativeJetZero

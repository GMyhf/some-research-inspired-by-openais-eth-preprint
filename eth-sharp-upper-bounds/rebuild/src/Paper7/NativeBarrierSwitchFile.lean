import Paper7.NativeBarrierWeights
import Paper7.NativeJetBinarySource

namespace Paper7.NativeBarrierSource
open NativeBinary NativeBarrier NativeBarrierHost NativePackets FinitePrecision
open PermissionJetRingRegisters PermissionCompanionPolynomial Polynomial
open scoped Polynomial

def switches {h:ℕ} (b:Ports h→Bool):List Bool:=List.ofFn (fun i=>b (.inl i))++List.ofFn (fun i=>b (.inr i))
theorem switches_length {h:ℕ} (b:Ports h→Bool):(switches b).length=2*h:=by
  simp only [switches,List.length_append,List.length_ofFn];omega

theorem read_left {h:ℕ} (b:Ports h→Bool) (i:Fin h):memory (switches b) i.val=b (.inl i):=by
  rw [switches,prefix_memory _ _ i.val (by simpa only [List.length_ofFn] using i.isLt)]
  simpa only [List.get_eq_getElem,List.getElem_ofFn] using
    memory_at (List.ofFn (fun j:Fin h=>b (.inl j))) ⟨i.val,by simpa only [List.length_ofFn] using i.isLt⟩
theorem read_right {h:ℕ} (b:Ports h→Bool) (i:Fin h):memory (switches b) (h+i.val:ℕ)=b (.inr i):=by
  have read:=suffix_memory (List.ofFn (fun j:Fin h=>b (.inl j))) (List.ofFn (fun j:Fin h=>b (.inr j))) i.val
  rw [List.length_ofFn] at read
  refine read.trans ?_
  simpa only [List.get_eq_getElem,List.getElem_ofFn] using
    memory_at (List.ofFn (fun j:Fin h=>b (.inr j))) ⟨i.val,by simpa only [List.length_ofFn] using i.isLt⟩

theorem actual_weights {h k r c:ℕ} (γ:SourceSeats.Word (k+1) r) (copies:Ports h↪Fin c)
    (b:Ports h→Bool) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (t:Word (k+2)) (ζ:AlgebraWord f w ell) (i:Fin h) (xy:Bool×Bool):
    let xs:=NativeJetBinaryPower.sourceFile ell (array f hm degree ζ)
      (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) (switches b)
    NativeBarrierFrontend.weights t ζ 0 h (memory xs) i.val xy=
      NativeBarrier.probePairs γ copies b
        (NativePackets.weights (packing γ copies b (table (AlgebraWord f w ell) h)).P t ζ) i xy:=by
  let payload:=PermissionJetInverseSource.file ell (array f hm degree ζ)
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
  have l:memory (switches b++payload) i.val=b (.inl i):=
    (prefix_memory _ _ _ (by rw [switches_length];have:=i.isLt;omega)).trans (read_left b i)
  have r:memory (switches b++payload) (i.val+h:ℕ)=b (.inr i):=by
    rw [Nat.add_comm i.val h]
    exact (prefix_memory _ _ _ (by rw [switches_length];have:=i.isLt;omega)).trans (read_right b i)
  dsimp only
  rw [NativeBarrier.probePairs,NativeBarrierKernel.omega,NativeBarrierKernel.omega]
  simp only [NativeBarrierFrontend.weights,NativeBarrierFrontend.sourceBits,Bool.false_eq_true,if_false,if_true,
    Nat.add_zero,Nat.zero_add]
  rw [show NativeJetBinaryPower.sourceFile ell (array f hm degree ζ)
    (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f) (switches b)=switches b++payload from rfl,l,r]

end Paper7.NativeBarrierSource
#print axioms Paper7.NativeBarrierSource.actual_weights

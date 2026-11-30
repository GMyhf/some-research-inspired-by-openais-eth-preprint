import Paper7.NativeJetStoreFrame
import Paper7.NativeBinaryBitwise
import Paper7.NativeBinaryMapTemplate

/-! A source witness bit masks an entire real coordinate array and
the result can be written back to a designated register bank. -/
namespace Paper7.NativeJetMask
open NativeBinary NativeFinite WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell MainReconstruction Polynomial
open scoped Polynomial

theorem zero_entry (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (r:Fin ell) (i:Fin (n+1)):
    array f hm degree (0:AlgebraWord f w ell) r i=0:=by
  rw [component,readJet,map_zero,Polynomial.coeff_zero,
    ←map_zero (NativeWords.reduce (AdjoinRoot f) w),coord_reduce]
  simp only [map_zero,Finsupp.zero_apply]

theorem false_memory (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (w ell a:ℕ):rep f hm degree (fun _=>false) a (0:AlgebraWord f w ell):=by
  intro r i hr hi
  rw [show array f hm degree (0:AlgebraWord f w ell) r i=0 from
    zero_entry f hm degree ⟨r,hr⟩ ⟨i,hi⟩]
  simp only [view_ofFn,encode,low_digits,ZMod.val_zero,Nat.zero_testBit]

theorem masked (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (m:ℤ→Bool) (a flag d:ℕ) (x:AlgebraWord f w ell)
    (ha:a+NativeJetStore.size w ell (n+1)≤d) (hf:flag<d)
    (ax:rep f hm degree m a x):
    let out:=rows 0 m (maskRows (NativeJetStore.size w ell (n+1)) a flag d)
    (∀j:ℕ,j<d → out j=m j) ∧ rep f hm degree out d (if m flag then x else 0):=by
  let S:=NativeJetStore.size w ell (n+1)
  let out:=rows 0 m (maskRows S a flag d)
  refine ⟨map_old S _ _ d _ m,?_⟩
  have room (r i:ℕ) (hr:r<ell) (hi:i<n+1):w*(r*(n+1)+i)+w≤S:=by
    simpa only [Nat.zero_add] using after w 0 _ _ (PermissionCoordinateGrid.address_lt _ _ _ _ hr hi)
  cases bit:m flag
  · simp only [Bool.false_eq_true,if_false]
    have all_:view out d S=view (fun _=>false) 0 S:=by
      rw [mask_zero S a flag d m ha hf bit]
      simp only [view_ofFn,low_digits,Nat.zero_testBit]
    intro r i hr hi
    exact (subview out (fun _=>false) d 0 S all_ _ w (room r i hr hi)).trans
      (false_memory f hm degree w ell 0 r i hr hi)
  · simp only [if_true]
    have all_:=mask_copy S a flag d m ha hf bit
    intro r i hr hi
    exact (subview out m d a S all_ _ w (room r i hr hi)).trans (ax r i hr hi)

def store (w ell e a flag d cap:ℕ):List Row:=
  maskRows (NativeJetStore.size w ell e) a flag (cap+1)++
    copyRows (NativeJetStore.size w ell e) (cap+1) d

theorem stored (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (m:ℤ→Bool) (a flag d cap:ℕ) (x:AlgebraWord f w ell)
    (ha:a+NativeJetStore.size w ell (n+1)≤cap+1) (hf:flag≤cap)
    (dest:d+NativeJetStore.size w ell (n+1)≤cap+1) (ax:rep f hm degree m a x):
    let out:=rows 0 m (store w ell (n+1) a flag d cap)
    (∀j:ℕ,j≤cap → (j<d ∨ d+NativeJetStore.size w ell (n+1)≤j) → out j=m j) ∧
      rep f hm degree out d (if m flag then x else 0):=by
  have first:=masked f hm degree m a flag (cap+1) x ha (by omega) ax
  dsimp only;simp only [store,rows_append]
  refine ⟨?_,NativeJetStore.copied f hm degree _ (cap+1) d _ (Or.inr dest) first.2⟩
  intro j hj away
  exact (copy_other _ _ _ j _ away).trans (first.1 j (by omega))

def storeT (w ell e a flag d cap:Term k):Family k:=
  .seq (maskTemplate (NativeJetStore.sizeT w ell e) a flag (cap.plus (.constant 1)))
    (copyTemplate (NativeJetStore.sizeT w ell e) (cap.plus (.constant 1)) d)

theorem printed (w ell e a flag d cap:Term k) (v:Fin k→ℕ):
    (storeT w ell e a flag d cap).rows v=
      store (w.eval v) (ell.eval v) (e.eval v) (a.eval v) (flag.eval v) (d.eval v) (cap.eval v):=by
  simp only [storeT,Family.rows,mask_template,copy_template,NativeJetStore.sizeT,
    Term.times_value,Term.plus,Term.eval,Bin.eval,store,NativeJetStore.size]

#print axioms masked
#print axioms stored
end Paper7.NativeJetMask

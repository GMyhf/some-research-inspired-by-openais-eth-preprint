import Paper7.NativeJetIntegerBlock
import Paper7.NativeJetPublicPower
import Paper7.NativeJetMask

/-! One original column reads its actual binary index, computes the
public moment power, masks by its original witness bit and updates
the complete growing-ring accumulator. -/
namespace Paper7.NativeMoment
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

def literalBase (w ell e h cap:ℕ):ℕ:=NativeJetInteger.unsignedEnd w ell e h cap
def powerCap (w ell e h cap:ℕ):ℕ:=literalBase w ell e h cap+NativeJetStore.size w ell e
def powerBase (w ell e h cap:ℕ):ℕ:=NativeJetPublicPower.base w (powerCap w ell e h cap)
def finalCap (w ell e h cap:ℕ):ℕ:=powerBase w ell e h cap+NativeJetStore.size w ell e

def stage (w ell e h a flag count table acc cap:ℕ):List Row:=
  NativeJetInteger.unsigned w ell e a h cap++
  NativeJetPublicPower.code w ell e (literalBase w ell e h cap) table (powerCap w ell e h cap) count++
  NativeJetMask.store w ell e (powerBase w ell e h cap) flag (powerBase w ell e h cap) (finalCap w ell e h cap)++
  NativeJetStore.linear true w ell e acc (powerBase w ell e h cap) acc (finalCap w ell e h cap)

theorem stage_value (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (m:ℤ→Bool) (h a flag count table_ acc cap:ℕ) (y:AlgebraWord f w ell)
    (ha:a+h≤cap+1) (hf:flag≤cap) (ht:table_+w*((n+1)*(n+1)*(n+1))≤cap+1)
    (ac:acc+NativeJetStore.size w ell (n+1)≤cap+1)
    (cur:rep f hm degree m acc y) (tc:tableHolds m (n+1) table_ (table (n:=n) f w)):
    let out:=rows 0 m (stage w ell (n+1) h a flag count table_ acc cap)
    (∀j:ℕ,j≤cap → (j<acc ∨ acc+NativeJetStore.size w ell (n+1)≤j) → out j=m j) ∧
    rep f hm degree out acc
      (y+if m flag then (NativeJetBinaryPower.number (fun i=>m (a+i:ℕ)) h:AlgebraWord f w ell)^count else 0):=by
  let S:=NativeJetStore.size w ell (n+1)
  let u:=literalBase w ell (n+1) h cap
  let c1:=powerCap w ell (n+1) h cap
  let p:=powerBase w ell (n+1) h cap
  let c2:=finalCap w ell (n+1) h cap
  have cu:cap+1≤u:=by
    unfold u literalBase NativeJetInteger.unsignedEnd NativeJetBinaryPower.pos
      NativeJetInteger.startBase NativeJetInteger.unitBase
    omega
  have uc:u+S=c1:=rfl
  have cp:c1+1≤p:=by unfold p powerBase NativeJetPublicPower.base;omega
  have pc:p+S=c2:=rfl
  let x:AlgebraWord f w ell:=(NativeJetBinaryPower.number (fun i=>m (a+i:ℕ)) h:ℕ)
  let m1:=rows 0 m (NativeJetInteger.unsigned w ell (n+1) a h cap)
  have lit:=NativeJetInteger.unsigned_value f hm degree w ell a h cap m ha
  have old1 (j:ℕ) (hj:j<cap+1):m1 j=m j:=lit.1 j (by omega)
  have cur1:=PermissionJetRingRegisters.unchanged f hm degree y old1 ac cur
  have tab1:=table_keep _ m m1 old1 ht tc
  let m2:=rows 0 m1 (NativeJetPublicPower.code w ell (n+1) u table_ c1 count)
  have pow_:=NativeJetPublicPower.value f hm degree m1 u table_ c1 count x (by omega) (by omega) lit.2 tab1
  have old2 (j:ℕ) (hj:j<cap+1):m2 j=m j:=(pow_.1 j (by omega)).trans (old1 j hj)
  have cur2:=PermissionJetRingRegisters.unchanged f hm degree y (fun j hj=>pow_.1 j (by omega)) ac cur1
  have flag2:m2 flag=m flag:=old2 flag (by omega)
  let m3:=rows 0 m2 (NativeJetMask.store w ell (n+1) p flag p c2)
  have mask_:=NativeJetMask.stored f hm degree m2 p flag p c2 (x^count) (by omega) (by omega) (by omega) pow_.2
  dsimp only at mask_
  rw [flag2] at mask_
  have old3 (j:ℕ) (hj:j<cap+1):m3 j=m j:=
    (mask_.1 j (by omega) (Or.inl (by omega))).trans (old2 j hj)
  have cur3:=NativeJetStore.keep f hm degree y mask_.1 (by omega : acc+S≤c2+1) (Or.inl (by omega)) cur2
  have final_:=NativeJetStore.linear_value f hm degree true m3 acc p acc c2 y
    (if m flag then x^count else 0) (by omega) (by omega) (by omega) cur3 mask_.2
  dsimp only;simp only [stage,rows_append]
  refine ⟨?_,?_⟩
  · intro j hj away
    exact (final_.1 j (by omega) away).trans (old3 j (by omega))
  · simpa only [act,if_true] using final_.2

def literalBaseT (w ell e h cap:Term k):Term k:=NativeJetInteger.unsignedEndT w ell e h cap
def powerCapT (w ell e h cap:Term k):Term k:=(literalBaseT w ell e h cap).plus (NativeJetStore.sizeT w ell e)
def powerBaseT (w ell e h cap:Term k):Term k:=NativeJetPublicPower.baseT w (powerCapT w ell e h cap)
def finalCapT (w ell e h cap:Term k):Term k:=(powerBaseT w ell e h cap).plus (NativeJetStore.sizeT w ell e)
def stageT (w ell e h a flag count table acc cap:Term k):Family k:=
  .seq (.seq (.seq
    (NativeJetInteger.unsignedT w ell e a h cap)
    (NativeJetPublicPower.codeT w ell e (literalBaseT w ell e h cap) table (powerCapT w ell e h cap) count))
    (NativeJetMask.storeT w ell e (powerBaseT w ell e h cap) flag (powerBaseT w ell e h cap) (finalCapT w ell e h cap)))
    (NativeJetStore.linearT true w ell e acc (powerBaseT w ell e h cap) acc (finalCapT w ell e h cap))

theorem stage_printed (w ell e h a flag count table acc cap:Term k) (v:Fin k→ℕ):
    (stageT w ell e h a flag count table acc cap).rows v=
      stage (w.eval v) (ell.eval v) (e.eval v) (h.eval v) (a.eval v) (flag.eval v) (count.eval v)
        (table.eval v) (acc.eval v) (cap.eval v):=by
  simp only [stageT,Family.rows,NativeJetInteger.unsigned_rows,NativeJetPublicPower.printed,
    NativeJetMask.printed,NativeJetStore.linear_rows,literalBaseT,powerCapT,powerBaseT,finalCapT,
    NativeJetInteger.unsigned_end,NativeJetPublicPower.baseT,NativeJetStore.sizeT,Term.plus,
    Term.times_value,Term.eval,Bin.eval,stage,literalBase,powerCap,powerBase,finalCap,
    NativeJetPublicPower.base,NativeJetStore.size]

#print axioms stage_value
#print axioms stage_printed
end Paper7.NativeMoment

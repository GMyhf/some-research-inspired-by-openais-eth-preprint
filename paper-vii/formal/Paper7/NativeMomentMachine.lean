import Paper7.NativeMomentSource
import Paper7.AlgebraPermissionCompanionCombined

/-! One fixed source program builds the original multiplication table
and evaluates an entire moment from the original binary column file. -/
namespace Paper7.NativeMoment
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial BigOperators

def tableBase (h N:ℕ):ℕ:=N*h+N
def accumulator (w n h N:ℕ):ℕ:=tableBase h N+w*((n+1)*(n+1)*(n+1))
def limit (w ell n h N:ℕ):ℕ:=accumulator w n h N+NativeJetStore.size w ell (n+1)
def allRows (w ell n h N count:ℕ):List Row:=
  PermissionCompanionTable.tableRows w n (tableBase h N) (accumulator w n h N)++
    code w ell (n+1) h 0 (N*h) count (tableBase h N) (accumulator w n h N) (limit w ell n h N) N
def moment (R:Type) [CommRing R] (N count:ℕ) (index:ℕ→ℕ) (bits:ℕ→Bool):R:=
  ∑j∈Finset.range N,if bits j then (index j:R)^count else 0

theorem source_output (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (w ell h N count:ℕ) (index:ℕ→ℕ) (bits:ℕ→Bool) (bounded:∀j,j<N → index j<2^h):
    let xs:=sourceFile h N index bits (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
    rep f hm degree (rows 0 (NativeBinary.memory xs) (allRows w ell n h N count))
      (accumulator w n h N) (moment (AlgebraWord f w ell) N count index bits):=by
  let e:=n+1;let t:=tableBase h N;let acc:=accumulator w n h N;let cap:=limit w ell n h N
  let c:=TruncatedProbeMenu.reduce w∘coeffs (n:=n) f
  let xs:=sourceFile h N index bits c
  let m:=NativeBinary.memory xs
  let mid:=rows 0 m (PermissionCompanionTable.tableRows w n t acc)
  have data_:=raw h N index bits c
  have eBound:e≤e*e*e:=by
    have pos:1≤e:=by omega
    have a:e≤e*e:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left e pos
    have b:e*e≤e*e*e:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (e*e) pos
    exact a.trans b
  obtain ⟨saved,produced⟩:=PermissionCompanionTable.produced t acc c m
    (Nat.add_le_add_left (Nat.mul_le_mul_left w eBound) t) le_rfl data_.2.2.2
  have table_:tableHolds mid e t (table (n:=n) f w):=by
    intro i j k hi hj hk
    change k<n+1 at hk
    simpa only [PermissionJetRingRegisters.table,PermissionCompanionSource.matrix,dif_pos hk,coeffAt,c]
      using produced ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
  have result_:=value f hm degree (w:=w) (ell:=ell) mid h 0 (N*h) count t acc cap N
    (by simp only [acc,accumulator,tableBase,Nat.zero_add,Nat.mul_comm h N];omega)
    (by unfold acc accumulator tableBase;omega) le_rfl (by unfold cap limit;omega) table_
  have sum_:(∑j∈Finset.range N,summand (AlgebraWord f w ell) mid h 0 (N*h) count j)=
      moment (AlgebraWord f w ell) N count index bits:=by
    apply Finset.sum_congr rfl
    intro j hj
    have jN:=Finset.mem_range.mp hj
    have fl:mid (N*h+j:ℕ)=bits j:=
      (saved _ (by unfold t tableBase;omega)).trans (data_.2.2.1 j jN)
    have rowend:h*j+h≤N*h:=by
      have le_:=Nat.mul_le_mul_left h (show j+1≤N by omega)
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm h N] at le_
      exact le_
    have num:NativeJetBinaryPower.number (fun i=>mid (h*j+i:ℕ)) h=index j:=by
      have same:NativeJetBinaryPower.number (fun i=>mid (h*j+i:ℕ)) h=
          NativeJetBinaryPower.number (fun i=>m (h*j+i:ℕ)) h:=by
        apply NativeJetBinaryPower.number_congr
        intro i hi
        exact saved _ (by unfold t tableBase;omega)
      rw [same,data_.2.1 j jN,Nat.mod_eq_of_lt (bounded j jN)]
    simp only [summand,Nat.zero_add,fl,num]
  dsimp only
  rw [allRows,rows_append]
  exact sum_ ▸ result_.2

def tableBaseT (h N:Term k):Term k:=(N.times h).plus N
def accumulatorT (w n h N:Term k):Term k:=
  let e:=n.plus (.constant 1)
  (tableBaseT h N).plus (w.times ((e.times e).times e))
def limitT (w ell n h N:Term k):Term k:=
  (accumulatorT w n h N).plus (NativeJetStore.sizeT w ell (n.plus (.constant 1)))
def allT (w ell n h N count:Term k):Family k:=
  let e:=n.plus (.constant 1);let t:=tableBaseT h N;let acc:=accumulatorT w n h N
  .seq (.seq (PermissionCompanionPrint.tableT w n t acc ((Term.constant 2).times e))
    (PermissionCompanionCombined.scatterT w e t acc))
    (codeT w ell e h (.constant 0) (N.times h) count t acc (limitT w ell n h N) N)

theorem all_printed (w ell n h N count:Term k) (v:Fin k→ℕ):
    (allT w ell n h N count).rows v=
      allRows (w.eval v) (ell.eval v) (n.eval v) (h.eval v) (N.eval v) (count.eval v):=by
  dsimp only [allT,Family.rows]
  rw [PermissionCompanionPrint.printed_table,PermissionCompanionCombined.scatter,printed]
  simp only [tableBaseT,accumulatorT,limitT,NativeJetStore.sizeT,Term.plus,Term.times_value,
    Term.eval,Bin.eval,allRows,tableBase,accumulator,limit,NativeJetStore.size,
    PermissionCompanionTable.tableRows,PermissionCompanionCombined.scatterCode]

@[irreducible] def machineFamily:Family 6:=allT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

#print axioms source_output
#print axioms all_printed
end Paper7.NativeMoment

import Paper7.NativeJetStoreFrame
import Paper7.AlgebraPermissionJetRingOne
import Paper7.AlgebraPermissionJetSeedFile

/-! A public bounded mode exponent is executed by an actual repeated
product loop. Its bound is polynomial in the numerical exponent;
arbitrary binary-length exponents use NativeJetBinaryPower instead. -/
namespace Paper7.NativeJetPublicPower
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

def base (w cap:ℕ):ℕ:=cap+1+w
def limit (w ell e cap:ℕ):ℕ:=base w cap+NativeJetStore.size w ell e
def loopRows (w ell e a t cap count:ℕ):List Row:=
  (List.range count).flatMap (fun _=>NativeJetStore.product w ell e a (base w cap) t (base w cap) (limit w ell e cap))
def code (w ell e a t cap count:ℕ):List Row:=
  PermissionJetSeedFile.full w (ell*e) (cap+1) (base w cap)++loopRows w ell e a t cap count

theorem loop_value (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (m:ℤ→Bool) (a t cap:ℕ) (x:AlgebraWord f w ell)
    (ha:a+NativeJetStore.size w ell (n+1)≤cap+1) (ht:t+w*((n+1)*(n+1)*(n+1))≤cap+1)
    (ax:rep f hm degree m a x) (tc:tableHolds m (n+1) t (table (n:=n) f w))
    (unit:rep f hm degree m (base w cap) (1:AlgebraWord f w ell)) (count:ℕ):
    let out:=rows 0 m (loopRows w ell (n+1) a t cap count)
    (∀j:ℕ,j≤cap → out j=m j) ∧ rep f hm degree out (base w cap) (x^count):=by
  induction count with
  | zero=>
    simp only [loopRows,List.range_zero,List.flatMap_nil,rows,pow_zero]
    exact ⟨fun _ _=>by trivial,unit⟩
  | succ i ih=>
    let mid:=rows 0 m (loopRows w ell (n+1) a t cap i)
    have old (j:ℕ) (hj:j<cap+1):mid j=m j:=ih.1 j (by omega)
    have live:=PermissionJetRingRegisters.unchanged f hm degree x old ha ax
    have tab:=table_keep _ m mid old ht tc
    have next_:=NativeJetStore.product_value f hm degree mid a (base w cap) t (base w cap)
      (limit w ell (n+1) cap) x (x^i)
      ⟨by change a+NativeJetStore.size w ell (n+1)≤limit w ell (n+1) cap+1;unfold limit base;omega,
        by change base w cap+NativeJetStore.size w ell (n+1)≤limit w ell (n+1) cap+1;unfold limit;omega,
        by unfold limit base;omega⟩ (by unfold limit;omega) live ih.2 tab
    dsimp only;simp only [loopRows,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
    refine ⟨?_,?_⟩
    · intro j hj
      exact (next_.1 j (by unfold limit base;omega) (Or.inl (by unfold base;omega))).trans (ih.1 j hj)
    · simpa only [pow_succ'] using next_.2

theorem value (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (m:ℤ→Bool) (a t cap count:ℕ) (x:AlgebraWord f w ell)
    (ha:a+NativeJetStore.size w ell (n+1)≤cap+1) (ht:t+w*((n+1)*(n+1)*(n+1))≤cap+1)
    (ax:rep f hm degree m a x) (tc:tableHolds m (n+1) t (table (n:=n) f w)):
    let out:=rows 0 m (code w ell (n+1) a t cap count)
    (∀j:ℕ,j≤cap → out j=m j) ∧ rep f hm degree out (base w cap) (x^count):=by
  let mid:=rows 0 m (PermissionJetSeedFile.full w (ell*(n+1)) (cap+1) (base w cap))
  have first:=PermissionJetRingOne.initialized f hm degree w ell (cap+1) (base w cap) m le_rfl
  have live:=PermissionJetRingRegisters.unchanged f hm degree x first.1 ha ax
  have tab:=table_keep _ m mid first.1 ht tc
  have result_:=loop_value f hm degree mid a t cap x ha ht live tab first.2 count
  dsimp only;simp only [code,rows_append]
  exact ⟨fun j hj=>(result_.1 j hj).trans (first.1 j (by omega)),result_.2⟩

def baseT (w cap:Term k):Term k:=(cap.plus (.constant 1)).plus w
def limitT (w ell e cap:Term k):Term k:=(baseT w cap).plus (NativeJetStore.sizeT w ell e)
def codeT (w ell e a t cap count:Term k):Family k:=
  .seq (PermissionJetSeedFile.fullT w (ell.times e) (cap.plus (.constant 1)) (baseT w cap))
    (.each count (NativeJetStore.productT w.up ell.up e.up a.up (baseT w cap).up t.up
      (baseT w cap).up (limitT w ell e cap).up))

theorem printed (w ell e a t cap count:Term k) (v:Fin k→ℕ):
    (codeT w ell e a t cap count).rows v=
      code (w.eval v) (ell.eval v) (e.eval v) (a.eval v) (t.eval v) (cap.eval v) (count.eval v):=by
  simp only [codeT,Family.rows,PermissionJetSeedFile.printed,NativeJetStore.product_rows,
    baseT,limitT,NativeJetStore.sizeT,Term.lifted,Term.plus,Term.times_value,Term.eval,Bin.eval,
    code,base,limit,loopRows,NativeJetStore.size]

#print axioms value
#print axioms printed
end Paper7.NativeJetPublicPower

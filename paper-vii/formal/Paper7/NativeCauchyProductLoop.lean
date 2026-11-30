import Paper7.NativeCauchyProductStep

/-! The real public grid loop maintains the product of exactly the
factors already visited, with the original designated omission. -/
namespace Paper7.NativeCauchyMachine
open NativeBinary NativeCauchy WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial BigOperators

def body (w ell e L t excluded a table cap:Term k):Family (k+1):=
  step w.up ell.up e.up L.up t.up excluded.up a.up table.up cap.up (.var (Fin.last k))
def loopRows (w ell e L t excluded a table cap:Term k) (v:Fin k→ℕ) (count:ℕ):List Row:=
  (List.range count).flatMap (fun i=>(body w ell e L t excluded a table cap).rows (extend v i))
noncomputable def accumulated {p:ℕ} {R:Type} [CommRing R] (T O:Word p) (z:R) (count:ℕ):R:=
  ∏i∈Finset.range count,if (i:Word p)=O then 1 else deltaUnit T (i:Word p) z

theorem loop_value (w ell e L t excluded a table_ cap:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ}
    (degree:f.natDegree=r+1) (ed:e.eval v=r+1)
    {p:ℕ} (T O:Word p) (power:L.eval v=2^p) (tv:t.eval v=T.val) (ov:excluded.eval v=O.val)
    (mem:ℤ→Bool) (z:AlgebraWord f (w.eval v) (ell.eval v))
    (ha:a.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤cap.eval v+1)
    (ht:table_.eval v+w.eval v*((r+1)*(r+1)*(r+1))≤cap.eval v+1)
    (az:rep f hm degree mem (a.eval v) z)
    (tc:tableHolds mem (r+1) (table_.eval v) (PermissionJetRingRegisters.table (n:=r) f (w.eval v)))
    (unit:rep f hm degree mem (cap.eval v+1) (1:AlgebraWord f (w.eval v) (ell.eval v)))
    (count:ℕ) (within:count≤L.eval v):
    let out:=rows 0 mem (loopRows w ell e L t excluded a table_ cap v count)
    (∀j:ℕ,j≤cap.eval v → out j=mem j) ∧
    rep f hm degree out (cap.eval v+1) (accumulated T O z count):=by
  induction count with
  | zero=>
    simp only [loopRows,List.range_zero,List.flatMap_nil,rows,accumulated,Finset.range_zero,Finset.prod_empty]
    exact ⟨fun _ _=>by trivial,unit⟩
  | succ i ih=>
    have first:=ih (by omega)
    let mid:=rows 0 mem (loopRows w ell e L t excluded a table_ cap v i)
    have old (j:ℕ) (hj:j<cap.eval v+1):mid j=mem j:=first.1 j (by omega)
    have zz:=PermissionJetRingRegisters.unchanged f hm degree z old ha az
    have tab:=table_keep _ mem mid old ht tc
    have qi:i<2^p:=by omega
    have next_:=step_value w.up ell.up e.up L.up t.up excluded.up a.up table_.up cap.up (.var (Fin.last k))
      (extend v i) f hm degree (by simpa only [Term.lifted] using ed)
      (Term.lifted w v i) (Term.lifted ell v i)
      T O (i:Word p) (by simpa only [Term.lifted] using power)
      (by simpa only [Term.lifted] using tv) (by simpa only [Term.lifted] using ov)
      (by simp only [Term.eval,extend,Fin.lastCases_last,ZMod.val_natCast,Nat.mod_eq_of_lt qi])
      mid (accumulated T O z i) z
      (by simpa only [Term.lifted] using ha) (by simpa only [Term.lifted] using ht)
      (by simpa only [Term.lifted] using zz) (by simpa only [Term.lifted] using tab)
      (by simpa only [Term.lifted] using first.2)
    dsimp only at next_
    simp only [Term.lifted] at next_
    have grow:loopRows w ell e L t excluded a table_ cap v (i+1)=
        loopRows w ell e L t excluded a table_ cap v i++(body w ell e L t excluded a table_ cap).rows (extend v i):=by
      simp only [loopRows,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    dsimp only;rw [grow,rows_append]
    refine ⟨fun j hj=>(next_.1 j hj).trans (first.1 j hj),?_⟩
    simpa only [accumulated,Finset.prod_range_succ,body] using next_.2

#print axioms loop_value
end Paper7.NativeCauchyMachine

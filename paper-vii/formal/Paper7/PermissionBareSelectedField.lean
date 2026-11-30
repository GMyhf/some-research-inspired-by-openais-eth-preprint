import Paper7.PermissionBareGuardedWrite
import Paper7.AlgebraPermissionExposedWriteLoop

/-! Search all bounded candidate values on the protected source
prefix and write the unique selected integer as one compact
MSB-first field. Only the fixed field width appears in the output. -/
namespace Paper7.PermissionBareSelectedField
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open PermissionExposedPackingFormula PermissionExposedWriting CircuitEncoding.Code
open PermissionBareGuardedWrite Public
def work (p:Formula (d+1)) (w dst cap:Term d):Family (d+1):=
  gate_ p (PermissionExposedWriteField.write w.up index dst.up cap.up) cap.up
def program (p:Formula (d+1)) (n w dst cap:Term d):Family d:=.each n (work p w dst cap)

theorem written (p:Formula (d+1)) (n w dst cap:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (base z:ℕ)
    (old:base≤dst.eval v) (room:dst.eval v+w.eval v≤cap.eval v)
    (small:z<n.eval v) (bounded:z<2^w.eval v)
    (checked:∀j<n.eval v,Means p (extend v j) m base (j=z)):
    Writes (cap.eval v) (dst.eval v) (field (w.eval v) z) m (rows 0 m ((program p n w dst cap).rows v)):=by
  let out:=fun l=>rows 0 m ((List.range l).flatMap (fun j=>(work p w dst cap).rows (extend v j)))
  let N:=n.eval v;let D:=dst.eval v;let W:=w.eval v;let C:=cap.eval v
  let bytes:=field W z
  have len:bytes.length=W:=field_length ..
  have iterate (l:ℕ) (limit:l≤N):
      (∀i:ℕ,i≤C → (i < D ∨ D+W ≤ i) → out l i=m i) ∧ (z<l→view (out l) D W=bytes):=by
    induction l with
    | zero=>exact ⟨fun _ _ _=>rfl,fun h=>(Nat.not_lt_zero _ h).elim⟩
    | succ l ih=>
      obtain ⟨saved,value_⟩:=ih (by omega)
      let env:=extend v l;let M:=out l
      have same:agree base M m:=fun i hi=>saved i (by change i≤cap.eval v;omega) (.inl (hi.trans_le old))
      have chk:=checked l (by change l<N;omega)
      have ctrl:p.value env M=true ↔ l=z:=by
        have eq:p.value env M=p.value env m:=(p.tree env).congr_mem M m base chk.1 same
        rw [eq];exact chk.2
      have eff (i:ℕ) (hi:i≤C):out (l+1) i=
          if p.value env M then rows 0 M ((PermissionExposedWriteField.write w.up index dst.up cap.up).rows env) i else M i:=by
        simp only [out,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
        exact effect p _ cap.up env M ((p.tree env).increase (by rw [Term.lifted];omega) chk.1) i (by rwa [Term.lifted])
      by_cases key:l=z
      · have selected:=ctrl.mpr key
        have wr:=field_ w.up index dst.up cap.up env M (by simp only [env,Term.lifted];exact room)
          (by rw [show index.eval env=l from index_value ..,key,Term.lifted];exact bounded)
        simp only [env,Term.lifted,index_value] at wr
        have fieldEq:field (w.eval v) l=bytes:=congrArg (field (w.eval v)) key
        rw [fieldEq] at wr
        constructor
        · intro i hi away;rw [eff i hi,if_pos selected]
          exact (wr.2 i hi (by rw [len];exact away)).trans (saved i hi away)
        · intro _
          apply Eq.trans _ (show view _ D W=bytes from len ▸ wr.1)
          apply view_congr;intro i hi;rw [eff _ (by omega),if_pos selected]
      · have skip:p.value env M=false:=Bool.eq_false_iff.mpr (fun h=>key (ctrl.mp h))
        constructor
        · intro i hi away;rw [eff i hi,skip];exact saved i hi away
        · intro inside;apply Eq.trans _ (value_ (by omega))
          apply view_congr;intro i hi;rw [eff _ (by omega),skip];rfl
  obtain ⟨outside,inside⟩:=iterate N le_rfl
  exact ⟨len ▸ inside small,fun i hi away=>outside i hi (len ▸ away)⟩

end Paper7.PermissionBareSelectedField
#print axioms Paper7.PermissionBareSelectedField.written

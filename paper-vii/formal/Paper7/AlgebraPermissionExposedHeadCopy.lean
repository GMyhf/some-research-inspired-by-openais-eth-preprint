import Paper7.AlgebraPermissionExposedReplySlice
import Paper7.AlgebraPermissionExposedPhysicalLiteral

/-! Read a variable-size unary-headed host record in high working RAM,
then copy exactly its data bytes into the current outgoing query. -/
namespace Paper7.PermissionExposedHeadCopy
open NativeBinary PermissionExposedWriting PermissionExposedReplySlice WordSimulation.MultiTape CounterCode.Stmt.Emitter
  Interpreter Flat BooleanTree CircuitLanguages.Preparation ResidueSlices

def from_ (b:Term d):Term (d+1):=afterT b.up (index d)
def body (b dst:Term d):Family (d+1):=copyTemplate (index d) (from_ b) dst.up
def program (b U dst cap:Term d):Family d:=
  let n:=U.plus (.constant 1)
  NativeOneHotParameter.code (body b dst) n ((b.plus U).plus (cap.plus (.constant 1))) (test b.up (index d))

theorem written (b U dst cap:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (xs:List Bool)
    (limit:xs.length≤U.eval v) (src:cap.eval v<b.eval v) (room:dst.eval v+xs.length≤cap.eval v)
    (flag:Head m (b.eval v) xs.length) (data:view m (b.eval v+xs.length+1) xs.length=xs):
    Writes (cap.eval v) (dst.eval v) xs m (rows 0 m ((program b U dst cap).rows v)):=by
  let w:=xs.length;let n:=U.plus (.constant 1);let k:=(b.plus U).plus (cap.plus (.constant 1))
  let P:=body b dst;let t:=extend v w;let s:=rows 0 m (P.rows t)
  let a:=NativeOneHotParameter.flagBase P n k
  have fee:k.eval v<a.eval v:=NativeFieldChoice.live_bound P n k v
  have kv:k.eval v=b.eval v+U.eval v+(cap.eval v+1):=rfl
  have ww:(index d).eval t=w:=index_eval ..
  have bb:(from_ b).eval t=b.eval v+w+1:=by change b.up.eval t+(index d).eval t+1=_;rw [Term.lifted,ww]
  have taken:=NativeOneHotParameter.chosen P n k (test b.up (index d)) v m w (by change w<U.eval v+1;omega)
    (by intro j hj;apply safe;rw [Term.lifted,index_eval];change j<U.eval v+1 at hj;change _<a.eval v;omega)
    (by intro j _;apply Bool.eq_iff_iff.mpr;rw [PermissionExposedReplySlice.tested,Term.lifted,index_eval,decide_eq_true_eq]
        exact ⟨fun h=>unique h flag,fun eq=>eq ▸ flag⟩)
  have select_:agree (cap.eval v+1) (rows 0 m ((program b U dst cap).rows v)) s:=
    fun j hj=>taken j (show j<a.eval v by omega)
  apply PermissionExposedPhysicalLiteral.transport _ _ _ m _ _ (room.trans (Nat.le_succ _)) select_
  change Writes _ _ _ _ (rows 0 m ((copyTemplate (index d) (from_ b) dst.up).rows t))
  rw [copy_template,ww,bb,Term.lifted]
  constructor
  · exact (copy_value w (b.eval v+w+1) (dst.eval v) m (.inr (by omega))).trans data
  · intro j _ hj;exact copy_other _ _ _ j m hj

#print axioms written
end Paper7.PermissionExposedHeadCopy

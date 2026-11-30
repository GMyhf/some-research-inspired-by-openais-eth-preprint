import Paper7.PermissionFixedProgramRun

/-! Read the last compact program field and return exactly its designated
earlier register. The selector reads from the computed opcode bank. -/
namespace Paper7.PermissionFixedProgramOutput
open SharedCircuit UniversalCodec PermissionBareRecordRelation PermissionFixedOpcodeTable PermissionFixedGateStep
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter BooleanTree NativeBinary
open CircuitLanguages.Preparation
def selection (S B:Term d):Rel d:=
  .ex S (.and (.read ((tag S B S).up.plus index)) (.read (PermissionFixedGateRelation.predAt (regs S B).up S.up index)))
def lastStep (S B:Term d):Family d:=
  let end_:=dest S B S;((selection S B).compile end_).source end_
theorem selected (S B:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (o:Fin (S.eval v)) (r:Fin (S.eval v)→Bool)
    (sel:∀j:Fin (S.eval v),m (start (S.eval v) (B.eval v)+S.eval v*size (S.eval v)+j.val:ℕ)=decide (o=j))
    (rs:∀j:Fin (S.eval v),m (R (S.eval v) (B.eval v)+(S.eval v-1-j.val):ℕ)=r j):
    let e:=R (S.eval v) (B.eval v)+S.eval v
    rows 0 m ((lastStep S B).rows v) e=r o:=by
  let s:=S.eval v;let b:=B.eval v;let e:=R s b+s
  obtain ⟨_,rg,tg,ed⟩:=terms S B S v
  have equivalence (j:ℕ) (hj:j<s):
      (Rel.and (.read ((tag S B S).up.plus index)) (.read (PermissionFixedGateRelation.predAt (regs S B).up S.up index))).holds
        (extend v j) m e ↔ o=⟨j,hj⟩ ∧ r ⟨j,hj⟩=true:=by
    have sz:s<size s:=by unfold size;omega
    have sf:start s b+s*size s+j<e:=by dsimp [e,R];rw [Nat.succ_mul];omega
    have rf:R s b+(s-1-j)<e:=by dsimp [e];omega
    simp only [Rel.holds,PermissionFixedGateRelation.predAt,Term.plus,Term.minus,Term.eval,Bin.eval,Term.lifted,index_value,tg,rg]
    rw [and_iff_right sf,and_iff_right rf,rs ⟨j,hj⟩,sel ⟨j,hj⟩,decide_eq_true_eq]
  have meaning:(selection S B).holds v m ((dest S B S).eval v) ↔ r o=true:=by
    rw [ed];constructor
    · rintro ⟨j,hj,h⟩;obtain ⟨eq,hv⟩:=(equivalence j hj).mp h;exact eq ▸ hv
    · intro h;exact ⟨o.val,o.isLt,(equivalence o.val o.isLt).mpr ⟨rfl,h⟩⟩
  let p:=(selection S B).compile (dest S B S)
  have correct:p.value v m=r o:=Bool.eq_iff_iff.mpr (((selection S B).compiled (dest S B S) v m).2.trans meaning)
  have result:=ResidueVerdict.formula ((dest S B S).eval v) p (dest S B S) v m
    ((selection S B).compiled (dest S B S) v m).1 le_rfl m (fun _ _=>rfl)
  rw [correct,ed] at result
  exact result.1

#print axioms selected
end Paper7.PermissionFixedProgramOutput

import Paper7.AlgebraPermissionExposedSourceScan

/-! The early zero-output branch examines the actual empty-clause
header. The search is bounded by the paid number of rows and the
length of the digit file, including formulas with no clauses. -/
namespace Paper7.PermissionExposedEmptyScan
open DefinitionalCNF PermissionIndexedFile PermissionExposedInputFile PermissionExposedVariableTest
  PermissionExposedSourceScan
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages.Preparation ResidueVerdict
open scoped Classical

def family (B M L b:Term d):Family d:=
  scan M L b ((guardF B.up.up L.up.up (realRow d) (bytePos d) 0).source (siteDst b))
noncomputable def cell {n:ℕ} (F:CNF (Fin n)) (c s:ℕ):Bool:=
  if h:c<F.length then decide (s=start F c ∧ 0=F[c].length) else false

theorem exists_ {n:ℕ} (F:CNF (Fin n)):
    (∃c<F.length,∃s≤(write F).length,cell F c s=true) ↔ []∈F:=by
  constructor
  · rintro ⟨c,cc,s,_,yes⟩
    rw [cell,dif_pos cc,decide_eq_true_eq] at yes
    have nil:=List.length_eq_zero_iff.mp yes.2.symm
    exact nil ▸ List.getElem_mem cc
  · intro mem
    obtain ⟨c,hc,eq⟩:=List.mem_iff_getElem.mp mem
    refine ⟨c,hc,start F c,?_,?_⟩
    · have bound:=room F ⟨c,hc⟩;exact (Nat.le_add_right (start F c) 1).trans ((Nat.le_add_right _ _).trans bound)
    · rw [cell,dif_pos hc,decide_eq_true_eq];exact ⟨rfl,by rw [eq];rfl⟩

theorem computed {n:ℕ} (F:CNF (Fin n)) (raw:ℤ→Bool) (known:Known F raw)
    (B M L N b:Term d) (v:Fin d→ℕ) (bb:B.eval v=width n F.length) (mm:M.eval v=F.length)
    (ll:L.eval v=(write F).length) (cap:L.eval v+(F.length+1)*(L.eval v+1)≤N.eval v) (after:N.eval v≤b.eval v):
    Works (N.eval v) (family B M L b) b v raw (decide ([]∈F)):=by
  have proof_:=searched M L b (N.eval v) _ v raw after (cell F) (by
    intro k hk s hs
    let c:Fin F.length:=⟨k,hk.trans_eq mm⟩
    let e:=values v k s
    obtain ⟨_,cr,sp,ap⟩:=coords v k s b
    have ch:=guarded F raw known B.up.up L.up.up (realRow d) (bytePos d) e 0 (N.eval v) c
      ((coords v k s B).1.trans bb) ((coords v k s L).1.trans ll) cr (by rw [sp,(coords v k s L).1];exact hs)
      (by rwa [(coords v k s L).1])
    have check:=ResidueVerdict.formula (N.eval v) _ (siteDst b) e raw ch.1 (by rw [ap];omega)
    have truth:(guardF B.up.up L.up.up (realRow d) (bytePos d) 0).value e raw=cell F k s:=by
      apply Bool.eq_iff_iff.mpr
      rw [ch.2,sp,cell,dif_pos c.isLt,decide_eq_true_eq];rfl
    exact truth ▸ check)
  have result_:(decide (∃c<M.eval v,∃s≤L.eval v,cell F c s=true))=decide ([]∈F):=by
    rw [mm,ll];exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,decide_eq_true_eq];exact exists_ F)
  exact result_ ▸ proof_

#print axioms computed
end Paper7.PermissionExposedEmptyScan

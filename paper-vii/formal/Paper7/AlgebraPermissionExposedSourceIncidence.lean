import Paper7.AlgebraPermissionExposedIndexedSlots
import Paper7.AlgebraPermissionExposedSourceScan

/-! Each incidence test reads the actual source bytes. Its three
public indices are an original clause, the original chronological
edge ordinal and a variable name in the signed input file. -/
namespace Paper7.PermissionExposedSourceIncidence
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedInputFile
  PermissionExposedVariableTest PermissionExposedVariableSlots PermissionExposedIndexedSlots
  PermissionExposedSourceOrdinal PermissionDiagonalOrder
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages.Preparation ResidueVerdict
open scoped Classical

def Record {n:ℕ} (F:CNF (Fin n)) (c:Fin F.length) (e x:ℕ):Prop:=
  ∃j:Fin F[c].length,(numbering F ⟨c,j⟩).val=e ∧ F[c][j].1.val=x

theorem slots_ {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (c:Fin F.length) (s e x:ℕ):
    (slots.any fun p=>decide (At_ F c s e x p))=decide (s=start F c.val ∧ Record F c e x):=by
  classical
  apply Bool.eq_iff_iff.mpr;rw [List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨p,_,yes⟩
    obtain ⟨⟨start_,_,valid,own⟩,ordinal⟩:=of_decide_eq_true yes
    refine ⟨start_,⟨p.2.val,valid⟩,?_,own⟩
    exact (position F ⟨c,⟨p.2.val,valid⟩⟩).trans ordinal.symm
  · rintro ⟨start_,j,edge,own⟩
    let w:Fin 4:=⟨F[c].length,by have:=three F[c] (List.getElem_mem c.isLt);omega⟩
    let p:Slot:=⟨w,j⟩
    refine ⟨p,covers p,decide_eq_true ⟨⟨start_,rfl,j.isLt,own⟩,?_⟩⟩
    exact edge.symm.trans (position F ⟨c,j⟩)

def probe (B L N x c e b:Term d):Family d:=any (next L) b
  (cases_ B.up L.up N.up x.up c.up (ResidueSlices.index d) e.up (next b.up) slots)

theorem row_ {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (raw:ℤ→Bool) (known:Known F raw)
    (B L N x c e b:Term d) (v:Fin d→ℕ) (row:Fin F.length)
    (bb:B.eval v=width n F.length) (ll:L.eval v=(write F).length) (cc:c.eval v=row.val)
    (cap:L.eval v+(F.length+1)*(L.eval v+1)≤N.eval v) (room:L.eval v+4+3*(B.eval v+1)+1+B.eval v≤N.eval v)
    (small:x.eval v≤N.eval v) (after:N.eval v≤b.eval v):
    Works (N.eval v) (probe B L N x c e b) b v raw (decide (Record F row (e.eval v) (x.eval v))):=by
  classical
  let hit:=fun s:ℕ=>decide (s=start F row.val ∧ Record F row (e.eval v) (x.eval v))
  have len:(next L).eval v=L.eval v+1:=rfl
  have calc_:=alternatives (N.eval v) (next L) b v raw after _ hit (by
    intro s hs
    let w:=extend v s
    have sv:(ResidueSlices.index d).eval w=s:=by simp only [w,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
    have limit:N.up.eval w=N.eval v:=Term.lifted ..
    have ax:(next b.up).eval w=b.eval v+1:=by change b.up.eval w+1=_;rw [Term.lifted]
    have proof_:=tested_all F raw known B.up L.up N.up x.up c.up (ResidueSlices.index d) e.up w row
      ((Term.lifted ..).trans bb) ((Term.lifted ..).trans ll) ((Term.lifted ..).trans cc)
      (by rw [sv,Term.lifted];rw [len] at hs;omega) (by rwa [Term.lifted,limit])
      (by rwa [Term.lifted,Term.lifted,limit]) (by rwa [Term.lifted,limit]) slots (next b.up) (by rw [limit,ax];omega)
    rw [slots_ F three,sv,show e.up.eval w=e.eval v from Term.lifted ..,show x.up.eval w=x.eval v from Term.lifted ..,limit] at proof_
    exact proof_)
  have eq:((List.range ((next L).eval v)).any hit)=decide (Record F row (e.eval v) (x.eval v)):=by
    apply Bool.eq_iff_iff.mpr;rw [List.any_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨j,_,yes⟩;exact (of_decide_eq_true yes).2
    · intro yes;refine ⟨start F row.val,List.mem_range.mpr ?_,decide_eq_true ⟨rfl,yes⟩⟩
      rw [len,ll];have:=PermissionExposedInputFile.room F row;omega
  exact eq ▸ calc_

#print axioms slots_
#print axioms row_
end Paper7.PermissionExposedSourceIncidence

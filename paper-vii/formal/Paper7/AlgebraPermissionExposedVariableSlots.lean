import Paper7.AlgebraPermissionExposedVariableTest

/-! Six possible positions in a width-three row are tested by fixed
Boolean control. Every successful match comes from the signed literal
at that position in the original variable-width file. -/
namespace Paper7.PermissionExposedVariableSlots
open DefinitionalCNF PermissionIndexedFile PermissionExposedInputFile PermissionExposedVariableTest
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat CircuitLanguages.Preparation ResidueVerdict
open scoped Classical

abbrev Slot:=Σk:Fin 4,Fin k.val
def slots:List Slot:=(List.finRange 4).flatMap fun k=>(List.finRange k.val).map (Sigma.mk k)
theorem covers (p:Slot):p∈slots:=by
  obtain ⟨k,j⟩:=p
  exact List.mem_flatMap.mpr ⟨k,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩

def either (b:Term d) (A B:Family d):Family d:=.seq A (.seq B (combine b (· || ·)))
theorem disjoined (N:ℕ) (b:Term d) (v:Fin d→ℕ) (raw:ℤ→Bool) (bound:N≤b.eval v)
    (A B:Family d) (x y:Bool) (a:Works N A b v raw x) (c:Works N B (next b) v raw y):
    Works N (either b A B) b v raw (x || y):=by
  intro m src
  let M:=rows 0 m (A.rows v);let R:=rows 0 M (B.rows v)
  obtain ⟨left_,old⟩:=a m src
  obtain ⟨right_,prev⟩:=c M (fun i hi=>(old i (by omega)).trans (src i hi))
  have inc:(next b).eval v=b.eval v+1:=rfl
  have hold:R (b.eval v)=x:=(prev _ (by rw [inc];omega)).trans left_
  obtain ⟨z,below⟩:=singleton b (next b) b (· || ·) v R
  simp only [either,Family.rows,rows_append]
  exact ⟨z.trans (by rw [hold,show R ((next b).eval v)=y from right_]),
    fun i hi=>(below i hi).trans ((prev i (by rw [inc];omega)).trans (old i hi))⟩

def casesOf (B L N var c s b:Term d):List Slot→Family d
  | []=>put b false
  | p::ps=>either b (record B L N var c s b p.1.val p.2.val) (casesOf B L N var c s (next b) ps)

theorem all_ {n:ℕ} (F:CNF (Fin n)) (raw:ℤ→Bool) (known:Known F raw)
    (B L N var c s:Term d) (v:Fin d→ℕ) (row:Fin F.length)
    (bb:B.eval v=width n F.length) (ll:L.eval v=(write F).length) (cc:c.eval v=row.val) (sl:s.eval v≤L.eval v)
    (cap:L.eval v+(F.length+1)*(L.eval v+1)≤N.eval v) (room:L.eval v+4+3*(B.eval v+1)+1+B.eval v≤N.eval v)
    (small:var.eval v≤N.eval v) (ps:List Slot) (b:Term d) (after:N.eval v≤b.eval v):
    Works (N.eval v) (casesOf B L N var c s b ps) b v raw
      (ps.any fun p=>decide (Match F row (s.eval v) p.1.val p.2.val (var.eval v))):=by
  induction ps generalizing b with
  | nil=>exact constant _ _ _ _ false
  | cons p ps ih=>
    have buf:(pointerT B s p.1.val p.2.val).eval v+B.eval v≤N.eval v:=by
      rw [addr];have kp:=p.1.isLt;have jp:=p.2.isLt
      have mul:=Nat.mul_le_mul_right (B.eval v+1) (show p.2.val≤3 by omega)
      omega
    exact disjoined _ _ _ _ after _ _ _ _ (tested F raw known B L N var c s b v row _ _ p.2.isLt bb ll cc sl cap buf small after)
      (ih (next b) (by change N.eval v≤b.eval v+1;omega))

def Occurs {n:ℕ} (F:CNF (Fin n)) (c:Fin F.length) (s a:ℕ):Prop:=
  s=start F c.val ∧ ∃j:Fin F[c].length,F[c][j].1.val=a

theorem semantics {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (c:Fin F.length) (s a:ℕ):
    (slots.any fun p=>decide (Match F c s p.1.val p.2.val a))=decide (Occurs F c s a):=by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨p,_,ok⟩
    obtain ⟨src,_,j,own⟩:=of_decide_eq_true ok
    exact ⟨src,⟨p.2.val,j⟩,own⟩
  · rintro ⟨src,j,own⟩
    let k:Fin 4:=⟨F[c].length,by have:=three F[c] (List.getElem_mem c.isLt);omega⟩
    let p:Slot:=⟨k,j⟩
    exact ⟨p,covers p,decide_eq_true ⟨src,rfl,j.isLt,own⟩⟩

#print axioms all_
#print axioms semantics
end Paper7.PermissionExposedVariableSlots

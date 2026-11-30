import Paper7.CircuitLanguageResidueDigits

namespace Paper7.CircuitLanguages.Relativized.CompactNumbers
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open PermissionUniversalPascal Preparation.ResidueDigits

theorem earlier (w C S i j q : ℕ) (m : ℤ→Bool) (a : j ≤ i) (b : i ≤ S) (h : q ≤ C):
    view (rows 0 m (grid w C S i)) (addr w C j q) (w+1)=BitStream.low (w+1) (num j q) []:=by
  induction i with
  | zero=>have eq:j=0:=by omega
          subst j;exact grid_value w C S 0 m b q h
  | succ i ih=>
    by_cases eq:j=i+1
    · subst j;exact grid_value w C S _ m b q h
    · have ji : j ≤ i:=by omega
      have fit:addr w C j q+(w+1)≤addr w C (i+1) 0:=(before w C j q h).trans (row w C _ _ (by omega))
      rw [grid,rows_append,keep _ _ _ _ _ (line_old w C i C S le_rfl (by omega) _) fit]
      exact ih ji (by omega)

/-- One physical Pascal rectangle contains every small numeral simultaneously. -/
theorem table (s N b : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    let M:=rows 0 m ((code s (inc N) b).rows v)
    (∀q : Term k,q.eval v≤N.eval v+1→∀i : Fin (s.eval v+1),q.eval v≠0→
      M ((place s q b).eval v+i:ℕ)=(q.eval v).testBit i) ∧ ∀j : ℕ,j≤b.eval v→M j=m j:=by
  let w:=s.eval v
  let n:=N.eval v
  let a:=(inc b).eval v
  have eq: (pred (inc N)).eval v=n:=by simp only [pred,Term.minus,Term.eval,Bin.eval,inc_eval,Nat.add_sub_cancel];rfl
  have ⟨computed,old⟩:=Preparation.ResiduePlacement.computed (publicGrid s (.constant 1) (pred (inc N))) (inc b) v m
  constructor
  · intro q bound i nz
    let j:=(pred q).eval v
    have j_eq:j=q.eval v-1:=rfl
    have le:j≤n:=by dsimp [n];omega
    have public_:=earlier w 1 n n j 1 (Preparation.ResiduePlacement.suffix a m) le le_rfl le_rfl
    have num_:num j 1=q.eval v:=by rw [num,Nat.choose_succ_self_right,j_eq];omega
    rw [num_] at public_
    have bit:=(low_at ..).mp public_ i
    let d:=addr w 1 j 1
    have dst:(place s q b).eval v=a+d:=by simp only [place,Term.plus,Term.eval,Bin.eval,address_eval];rfl
    rw [dst,Nat.add_assoc]
    apply (computed (d+i.val)).trans
    rw [public_rows];change rows 0 _ (grid w 1 ((pred (inc N)).eval v) ((pred (inc N)).eval v)) _=_
    rw [eq];exact bit
  · intro i hi;exact old i (by rw [inc_eval];omega)

end Paper7.CircuitLanguages.Relativized.CompactNumbers
#print axioms Paper7.CircuitLanguages.Relativized.CompactNumbers.table





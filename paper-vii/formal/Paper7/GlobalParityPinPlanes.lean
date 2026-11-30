import Paper7.GlobalParityPermissionNumbers
import Paper7.GlobalParityHostArcs
import Paper7.GlobalParityClauseBlocks

/-! The two true permission clauses are printed for every negative and
positive copy of each nonloop arc. Only the unary literal reads its live
sign from the original indexed matrix word. -/
namespace Paper7.GlobalParityPinPlanes
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityClauseBlocks GlobalParityPublicArcNames GlobalParityPermissionNumbers OrdinaryPermissions
open PermanentEncoding HCSwitch
def column (i s:Term k):Term k:= s.plus ((Term.constant 1).minus ((Term.constant 1).minus ((s.plus (.constant 1)).minus i)))
theorem column_ (i s:Term k) (v:Fin k→ℕ):(column i s).eval v=col (i.eval v) (s.eval v):=by
  change s.eval v+(1-(1-(s.eval v+1-i.eval v)))=_;unfold col;split <;>omega
def entry (D K n i j side:Term k):Blocks Cl k:=
  let w:=K.plus (.constant 1);let e:=(i.times (D.minus (.constant 1))).plus j
  let p:=(n.plus (e.times w)).plus side
  let cell:=(((i.times D).plus (column i j)).times w).plus side
  .append (.one [(p,Sign.cell cell)]) (.test side (.constant 0)
    (.one [fixed e true,fixed p true]) (.one [fixed e false,fixed p true]))
def spell (m:ℕ→Bool) (D K n i j s:ℕ):DefinitionalCNF.CNF ℕ:=
  let e:=i*(D-1)+j;let p:=n+e*(K+1)+s
  [[(p,m ((i*D+col i j)*(K+1)+s))],[(e,decide (s=0)),(p,true)]]
theorem entry_ (m:ℕ→Bool) (D K n i j side:Term k) (v:Fin k→ℕ):
    (entry D K n i j side).denote (clauseValue m) v=spell m (D.eval v) (K.eval v) (n.eval v) (i.eval v) (j.eval v) (side.eval v):=by
  unfold entry;rw [Blocks.denote,Blocks.denote,Blocks.denote]
  change [[(_,m _)]]++(if side.eval v≤0 then _ else _)=_
  by_cases h:side.eval v=0
  all_goals simp only [h,le_refl,if_true,Nat.le_zero,if_false,Blocks.denote,clauseValue,litValue,fixed,signValue,
    List.map_cons,List.map_nil,List.singleton_append,spell,decide_true,decide_false]
  all_goals simp only [Term.plus,Term.eval,Bin.eval,Term.times_value,column_,Term.minus]
  rw [h]
def plane (D K n:Term k):Blocks Cl k:=
  .each D (.each (D.up.minus (.constant 1)) (.each (K.up.up.plus (.constant 1))
    (entry D.up.up.up K.up.up.up n.up.up.up (idx _).up.up (idx _).up (idx _))))
def cells (m:ℕ→Bool) (D K n:ℕ):=(List.range D).flatMap (fun i=>(List.range (D-1)).flatMap
  (fun j=>(List.range (K+1)).flatMap (spell m D K n i j)))
theorem cells_ (m:ℕ→Bool) (D K n:Term k) (v:Fin k→ℕ):
    (plane D K n).denote (clauseValue m) v=cells m (D.eval v) (K.eval v) (n.eval v):=by
  rw [plane,Blocks.denote,cells];apply List.flatMap_congr;intro i _
  rw [Blocks.denote];change (List.range (D.up.eval (extend v i)-1)).flatMap _=_;rw [Term.lifted]
  apply List.flatMap_congr;intro j _
  rw [Blocks.denote];change (List.range (K.up.up.eval (extend (extend v i) j)+1)).flatMap _=_;rw [Term.lifted,Term.lifted]
  apply List.flatMap_congr;intro a _;rw [entry_];simp only [Term.lifted,idx_val]
def edge (d:ℕ) (s:Fin (d+1)) (j:Fin d):Edge (loopless (d+1)):=(pair_ d).symm (s,j)
theorem edge_ (s:Fin (d+1)) (j:Fin d):((edge d s j).val.1.val=s.val) ∧ ((edge d s j).val.2.val=col s.val j.val) ∧
    (number d (edge d s j)).val=s.val*d+j.val:=by
  refine ⟨rfl,rfl,?_⟩
  change (finProdFinEquiv (pair_ d ((pair_ d).symm (s,j)))).val=_;rw [Equiv.apply_symm_apply];change j.val+d*s.val=_;ring
#print axioms cells_
end Paper7.GlobalParityPinPlanes


import Paper7.AlgebraPermissionExposedVariableSlots
import Paper7.AlgebraPermissionExposedSourceOrdinal
import Paper7.AlgebraPermissionExposedOccurrenceCounter

/-! A signed compact-CNF literal is tested at its chronological
occurrence ordinal. The additional public address comparison includes
the whole prefix of the candidate row and handles the first slot
with no subtraction underflow. -/
namespace Paper7.PermissionExposedIndexedSlots
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedInputFile
  PermissionExposedVariableTest PermissionExposedVariableSlots PermissionExposedSourceOrdinal
  PermissionExposedOccurrenceCounter PermissionDiagonalOrder
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages.Preparation ResidueVerdict
open scoped Classical

def take_ (B c e:Term d) (j:ℕ):=bytes B c (e.minus (.constant j))
def leaf (B L N name c s e b:Term d) (p:Slot):Family d:=
  let j:=p.2.val
  .branch ((Term.constant j).minus e) (.constant 0)
    (.branch (take_ B c e j) s (record B L N name c s b p.1.val j) (put b false)) (put b false)
def At_ {n:ℕ} (F:CNF (Fin n)) (row:Fin F.length) (s e name:ℕ) (p:Slot):Prop:=
  Match F row s p.1.val p.2.val name ∧ e=total (F.take row.val)+p.2.val

theorem locate {n:ℕ} (F:CNF (Fin n)) (row:Fin F.length) (s e name:ℕ) (p:Slot):
    At_ F row s e name p ↔ p.2.val≤e ∧
      3*width n F.length+1+row.val+(e-p.2.val)*(width n F.length+2)=s ∧
      Match F row s p.1.val p.2.val name:=by
  constructor
  · rintro ⟨match_,ordinal⟩
    refine ⟨by omega,?_,match_⟩
    rw [match_.1,offset _ _ row.isLt.le,ordinal,Nat.add_sub_cancel]
  · rintro ⟨le_,pos,match_⟩
    refine ⟨match_,?_⟩
    have start_:=match_.1
    have eq: start F row.val=3*width n F.length+1+row.val+(e-p.2.val)*(width n F.length+2):=start_.symm.trans pos.symm
    have rank_:e-p.2.val=total (F.take row.val):=(identified F row _).mp eq
    omega

theorem tested_ {n:ℕ} (F:CNF (Fin n)) (raw:ℤ→Bool) (known:Known F raw)
    (B L N name c s e b:Term d) (v:Fin d→ℕ) (row:Fin F.length) (p:Slot)
    (bb:B.eval v=width n F.length) (ll:L.eval v=(write F).length) (cc:c.eval v=row.val) (sl:s.eval v≤L.eval v)
    (cap:L.eval v+(F.length+1)*(L.eval v+1)≤N.eval v) (room:L.eval v+4+3*(B.eval v+1)+1+B.eval v≤N.eval v)
    (small:name.eval v≤N.eval v) (after:N.eval v≤b.eval v):
    Works (N.eval v) (leaf B L N name c s e b p) b v raw (decide (At_ F row (s.eval v) (e.eval v) (name.eval v) p)):=by
  classical
  have buf:(pointerT B s p.1.val p.2.val).eval v+B.eval v≤N.eval v:=by
    rw [addr];have kp:=p.1.isLt;have jp:=p.2.isLt
    have mul:=Nat.mul_le_mul_right (B.eval v+1) (show p.2.val≤3 by omega)
    omega
  have first:((Term.constant p.2.val).minus e).eval v=p.2.val-e.eval v:=rfl
  have second:(take_ B c e p.2.val).eval v=3*width n F.length+1+row.val+(e.eval v-p.2.val)*(width n F.length+2):=by
    rw [take_,value,bb,cc];rfl
  by_cases ok:p.2.val≤e.eval v
  · by_cases eq:(take_ B c e p.2.val).eval v=s.eval v
    · have hit:(At_ F row (s.eval v) (e.eval v) (name.eval v) p)↔Match F row (s.eval v) p.1.val p.2.val (name.eval v):=by
        rw [locate,←second];simp only [ok,eq,true_and]
      have read_:=tested F raw known B L N name c s b v row _ _ p.2.isLt bb ll cc sl cap buf small after
      intro m agree_;simpa only [leaf,Family.rows,first,Term.eval,Nat.sub_eq_zero_of_le ok,if_pos rfl,if_pos eq,hit] using read_ m agree_
    · have no:¬At_ F row (s.eval v) (e.eval v) (name.eval v) p:=fun h=>eq (second.trans ((locate F row _ _ _ p).mp h).2.1)
      intro m agree_;simpa only [leaf,Family.rows,first,Term.eval,Nat.sub_eq_zero_of_le ok,if_pos rfl,if_neg eq,decide_eq_false no] using (constant (N.eval v) b v raw false m agree_)
  · have no:¬At_ F row (s.eval v) (e.eval v) (name.eval v) p:=fun h=>ok ((locate F row _ _ _ p).mp h).1
    intro m agree_;simpa only [leaf,Family.rows,first,Term.eval,if_neg (by omega:p.2.val-e.eval v≠0),decide_eq_false no] using (constant (N.eval v) b v raw false m agree_)

def cases_ (B L N name c s e b:Term d):List Slot→Family d
  | []=>put b false
  | p::ps=>either b (leaf B L N name c s e b p) (cases_ B L N name c s e (next b) ps)

theorem tested_all {n:ℕ} (F:CNF (Fin n)) (raw:ℤ→Bool) (known:Known F raw)
    (B L N name c s e:Term d) (v:Fin d→ℕ) (row:Fin F.length)
    (bb:B.eval v=width n F.length) (ll:L.eval v=(write F).length) (cc:c.eval v=row.val) (sl:s.eval v≤L.eval v)
    (cap:L.eval v+(F.length+1)*(L.eval v+1)≤N.eval v) (room:L.eval v+4+3*(B.eval v+1)+1+B.eval v≤N.eval v)
    (small:name.eval v≤N.eval v) (ps:List Slot) (b:Term d) (after:N.eval v≤b.eval v):
    Works (N.eval v) (cases_ B L N name c s e b ps) b v raw
      (ps.any fun p=>decide (At_ F row (s.eval v) (e.eval v) (name.eval v) p)):=by
  induction ps generalizing b with
  | nil=>exact constant _ _ _ _ false
  | cons p ps ih=>
    exact disjoined _ _ _ _ after _ _ _ _ (tested_ F raw known B L N name c s e b v row p bb ll cc sl cap room small after)
      (ih (next b) (by change N.eval v≤b.eval v+1;omega))

#print axioms locate
#print axioms tested_all
end Paper7.PermissionExposedIndexedSlots

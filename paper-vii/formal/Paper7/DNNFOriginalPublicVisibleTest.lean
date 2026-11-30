import Paper7.DNNFOriginalPublicPartitionBits

/-! A generated Boolean formula decides membership of each actual gate
label in the visible interval directly from the original binary cutoff.
It checks a differing bit and all higher positions. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer Origins.Operand

theorem width_lift (p : Ports (Term d)) (v : Fin d→ℕ) (x : ℕ):(cutWidth p.up).eval (extend v x)=(cutWidth p).eval v:=by
  change p.a.up.eval (extend v x)+1=p.a.eval v+1;rw [Term.lifted]

def higher (p : Ports (Term d)) (c i j : Term d):Formula d:=
  ClauseScan.every (cutWidth p) (whenLT j.up (last d)
    (.binary (· == ·) (nameBit p.up i.up (last d)) (cutBit c.up (last d))) (.fixed true))

theorem higher_value {p : Ports (Term d)} {v : Fin d→ℕ} {c : Term d} {D : DAG V g} {e : V≃Fin m}
    (X:Partition (p.values v) (c.eval v) cut mode e D mem) (i j : Term d) (t : Fin g) (iv:i.eval v=t.val):
    (higher p c i j).Yields v mem ((cutLimit p c).eval v)
      (decide (∀k : Fin ((cutWidth p).eval v),j.eval v<k.val→(nameNumber e (D.node t)).testBit k.val=cut.testBit k.val)):=by
  let W:=(cutWidth p).eval v
  let n:=nameNumber e (D.node t)
  let f:=fun k : Fin W=>if j.eval v<k.val then (n.testBit k.val==cut.testBit k.val) else true
  have iff_:(∀k : Fin W,f k=true)↔(∀k : Fin W,j.eval v<k.val→n.testBit k.val=cut.testBit k.val):=by
    constructor
    · intro H k hk;simpa only [f,if_pos hk,beq_iff_eq] using H k
    · intro H k;by_cases h:j.eval v<k.val <;> simp [f,h,H k]
  have eq:decide (∀k : Fin W,f k=true)=decide (∀k : Fin W,j.eval v<k.val→n.testBit k.val=cut.testBit k.val):=by
    apply Bool.eq_iff_iff.mpr;simpa only [decide_eq_true_eq] using iff_
  rw [←eq]
  apply every_fin (cutWidth p) _ v mem _ W f rfl
  intro k
  have X':=X.up k.val
  have l:=name_bit X' i.up (last d) t ((Term.lifted ..).trans iv)
  have r:=cut_bit X' (last d) (by rw [last_value,width_lift];exact k.isLt)
  rw [last_value] at l r
  have cmp:=binary_results (· == ·) _ _ l r
  have res:=lift_lt j.up (last d) _ _ cmp (fixed_yields true (extend v k.val) mem ((cutLimit p.up c.up).eval (extend v k.val)))
  rw [Term.lifted,last_value,cut_lift] at res;exact res

def witness (p : Ports (Term d)) (c i j : Term d):Formula d:=
  .binary (· && ·) (.binary (fun a b=>!a && b) (nameBit p i j) (cutBit c j)) (higher p c i j)
def visible (p : Ports (Term d)) (c i : Term d):Formula d:=
  .any (cutWidth p) (witness p.up c.up i.up (last d))

theorem visible_value {p : Ports (Term d)} {v : Fin d→ℕ} {c : Term d} {D : DAG V g} {e : V≃Fin m}
    (X:Partition (p.values v) (c.eval v) cut mode e D mem) (i : Term d) (t : Fin g) (iv:i.eval v=t.val):
    (visible p c i).Yields v mem ((cutLimit p c).eval v) (decide (nameNumber e (D.node t)<cut)):=by
  let W:=(cutWidth p).eval v
  let n:=nameNumber e (D.node t)
  let f:=fun j : Fin W=>(!n.testBit j.val && cut.testBit j.val) && decide (∀k : Fin W,j.val<k.val→n.testBit k.val=cut.testBit k.val)
  have size:n<2^W:=by
    have a:p.a.eval v=addressWidth m:=X.arity
    change n<2^(p.a.eval v+1);rw [a];exact (name_fit e _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have eq:(List.finRange W).any f=decide (n<cut):=by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,←smaller_iff W n cut size X.endpoint]
    simp only [List.any_eq_true,List.mem_finRange,true_and,f,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,Smaller]
    constructor
    · rintro ⟨j,⟨a,b⟩,upper⟩;exact ⟨j.val,j.isLt,a,b,fun k hk=>upper ⟨k,hk⟩⟩
    · rintro ⟨j,hj,a,b,upper⟩;exact ⟨⟨j,hj⟩,⟨a,b⟩,fun k=>upper k.val k.isLt⟩
  rw [←eq];apply some_fin (cutWidth p) _ v mem _ W f rfl
  intro j
  let v':=extend v j.val
  have X':=X.up j.val
  have l:=name_bit X' i.up (last d) t ((Term.lifted ..).trans iv)
  have r:=cut_bit X' (last d) (by rw [last_value,width_lift];exact j.isLt)
  have h:=higher_value X' i.up (last d) t ((Term.lifted ..).trans iv)
  rw [last_value] at l r;rw [last_value,width_lift] at h
  have res:=binary_results (· && ·) _ _ (binary_results (fun a b=>!a && b) _ _ l r) h
  rw [cut_lift] at res;exact res

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.visible_value

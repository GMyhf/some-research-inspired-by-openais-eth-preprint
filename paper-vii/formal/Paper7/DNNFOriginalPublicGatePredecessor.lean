import Paper7.DNNFOriginalPublicGateReads

/-! An indirect gate reference is reconstructed from the finite field
at its actual local pointer width. Bits above that width are zero,
including on nullary gates and gate zero. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer Origins.Operand

def childNumber (z : Gate V (Fin n)) (side : Bool):ℕ:=match z with | .branch _ f=>(f side).val | _=>0
theorem predecessor_digit (e : V≃Fin m) (z : Gate V (Fin n)) (side : Bool) (j : Fin (addressWidth n)):
    gatePins e z (.child side j)=(childNumber z side).testBit j.val:=by cases z <;> simp [childNumber,gatePins]

theorem past_width (z : Gate V (Fin n)) (side : Bool) (j : ℕ) (high:addressWidth n≤j):
    (childNumber z side).testBit j=false:=by
  cases z with
  | lit=>simp [childNumber]
  | const=>simp [childNumber]
  | branch op f=>
    apply Nat.testBit_lt_two_pow
    exact (f side).isLt.trans_le ((Nat.le_pow_clog (by decide : 1<2) n).trans (Nat.pow_le_pow_right (by decide) high))

def predecessorBit (p : Ports (Term d)) (i j : Term d) (side : Bool):Formula d:=
  .binary (· && ·) (widthField p i j) (field p i (.child side) j)

theorem predecessor_bit {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} (B:GateMemory (p.values v) e D mem)
    (i j : Term d) (t : Fin g) (side : Bool) (iv:i.eval v=t.val) (low:j.eval v<p.bound.eval v):
    (predecessorBit p i j side).Yields v mem ((endGates p).eval v) ((childNumber (D.node t) side).testBit (j.eval v)):=by
  have hi:i.eval v<g:=iv ▸ t.isLt
  have wide:=width_value B i j hi.le low
  rw [iv] at wide
  by_cases h:j.eval v<addressWidth t.val
  · let k:Fin (addressWidth t.val):=⟨j.eval v,h⟩
    have rd:=read_pin B i j t (.child side k) iv rfl low
    rw [predecessor_digit] at rd
    have b:=binary_results (· && ·) _ _ wide rd
    simp only [decide_eq_true h,Bool.true_and] at b;exact b
  · have raw:=any_field B i j (.child side) hi low
    have b:=binary_results (· && ·) _ _ wide raw
    simp only [decide_eq_false h,Bool.false_and] at b
    rw [past_width _ _ _ (Nat.le_of_not_gt h)]
    exact b

def childMatch (p : Ports (Term d)) (i x : Term d) (side : Bool):Formula d:=
  ClauseScan.every p.bound (.binary (· == ·) (predecessorBit p.up i.up (last d) side) (known p.up (last d) x.up))

theorem candidate_value {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} (B:GateMemory (p.values v) e D mem)
    (i x : Term d) (t : Fin g) (u : Fin t.val) (side : Bool) (iv:i.eval v=t.val) (xv:x.eval v=u.val):
    (childMatch p i x side).Yields v mem ((endGates p).eval v) (decide (childNumber (D.node t) side=u.val)):=by
  let K:=p.bound.eval v
  have hk:g<K:=B.size
  have cn:childNumber (D.node t) side<K:=by
    cases D.node t with
    | const=>exact Nat.zero_lt_of_lt hk
    | lit=>exact Nat.zero_lt_of_lt hk
    | branch b f=>exact (f side).isLt.trans (t.isLt.trans hk)
  let a:Fin K:=⟨childNumber (D.node t) side,cn⟩
  let b:Fin K:=⟨u.val,u.isLt.trans (t.isLt.trans hk)⟩
  let bitValue:=fun j : Fin K=>a.val.testBit j.val==b.val.testBit j.val
  have eq:decide (∀j,bitValue j=true)=decide (childNumber (D.node t) side=u.val):=by
    simp only [bitValue,beq_iff_eq,low_bits,Fin.ext_iff];rfl
  rw [←eq];apply every_fin p.bound _ v mem _ K bitValue rfl
  intro j
  have l:=predecessor_bit (B.up j.val) i.up (last d) t side ((Term.lifted ..).trans iv)
    (by change (last d).eval (extend v j.val)<p.bound.up.eval (extend v j.val);rw [last_value,Term.lifted];exact j.isLt)
  have r:=number_read (B.up j.val) (last d) x.up
    (by change (last d).eval (extend v j.val)<p.bound.up.eval (extend v j.val);rw [last_value,Term.lifted];exact j.isLt)
    (by change x.up.eval (extend v j.val)<p.bound.up.eval (extend v j.val)+p.bound.up.eval (extend v j.val);rw [Term.lifted,Term.lifted,xv];exact b.isLt.trans_le (Nat.le_add_right ..))
  rw [last_value] at l
  rw [last_value,Term.lifted,xv] at r
  have bit:=binary_results (· == ·) _ _ l r
  rw [end_lift] at bit;exact bit

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.candidate_value

import Paper7.DNNFOriginalPublicGateProjectionModel

/-! All gate and numeral accesses of the forward liveness passes have
concrete earlier addresses. A position belongs to a local pointer field
exactly when some possible child index sets that binary digit. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer Origins.Operand

def total (p : Ports (Term d)) := (p.n.times p.r).times (.constant 5)
def field (p : Ports (Term d)) (i : Term d) (c : Column) (j : Term d):Formula d:=.bit (fieldOp p.end_ p.bound i c j)
theorem GateMemory.up {p : Ports (Term d)} {v : Fin d→ℕ} (B:GateMemory (p.values v) e D mem) (j : ℕ):
    GateMemory (p.up.values (extend v j)) e D mem:=by rw [raised];exact B

theorem total_count {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} (B:GateMemory (p.values v) e D mem):
    (total p).eval v=g:=by simp only [total,Term.times_value,Term.eval];exact B.gateCount

theorem upper_eq {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} (B:GateMemory (p.values v) e D mem):
    (endGates p).eval v=p.end_.eval v+g*(6*p.bound.eval v):=by
  rw [←total_count B]
  simp only [endGates,total,span,Term.plus,Term.eval,Bin.eval,Term.times_value]
  ring

theorem end_lift (p : Ports (Term d)) (v : Fin d→ℕ) (i : ℕ):
    (endGates p.up).eval (extend v i)=(endGates p).eval v:=by
  simp only [endGates,span,Term.times_value,Term.plus,Term.eval,Bin.eval]
  simp only [Ports.up,Ports.map,Term.lifted]

theorem number_read {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} (B:GateMemory (p.values v) e D mem)
    (j x : Term d) (hj:j.eval v<p.bound.eval v) (hx:x.eval v<p.bound.eval v+p.bound.eval v):
    (known p j x).Yields v mem ((endGates p).eval v) ((x.eval v).testBit (j.eval v)):=by
  have b:=B.bits (j.eval v) hj (x.eval v) hx
  apply bit_yields <;> rw [digitOp,MaskTable.operand_value]
  · exact b.1.trans_le (by rw [upper_eq B];exact Nat.le_add_right ..)
  · exact b.2

theorem any_field {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} (B:GateMemory (p.values v) e D mem)
    (i j : Term d) (c : Column) (hi:i.eval v<g) (hj:j.eval v<p.bound.eval v):
    (field p i c j).Yields v mem ((endGates p).eval v)
      (mem (fieldAt (p.end_.eval v) (p.bound.eval v) (i.eval v) c (j.eval v))):=by
  apply bit_yields <;> rw [field_op]
  · rw [upper_eq B];exact field_inside _ _ _ _ _ _ hi hj

theorem read_pin {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} {e : V≃Fin m} (B:GateMemory (p.values v) e D mem)
    (i j : Term d) (t : Fin g) (q : GatePin (addressWidth m) t.val) (iv:i.eval v=t.val) (jv:j.eval v=digit q)
    (low:digit q<p.bound.eval v):
    (field p i (Column.ofPin q) j).Yields v mem ((endGates p).eval v) (gatePins e (D.node t) q):=by
  have F:=any_field B i j (Column.ofPin q) (iv ▸ t.isLt) (jv ▸ low)
  rw [iv,jv] at F
  exact ⟨F.1,F.2.trans (B.fields t q)⟩

def widthField (p : Ports (Term d)) (n j : Term d):Formula d:=.any n (known p.up j.up (last d))

theorem width_test (n j : ℕ):((List.finRange n).any (fun t=>t.val.testBit j))=decide (j<addressWidth n):=by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_finRange,true_and,decide_eq_true_eq]
  rw [show addressWidth n=Nat.clog 2 n from rfl,Nat.lt_clog_iff_pow_lt (by decide)]
  constructor
  · rintro ⟨i,h⟩
    by_contra! upper
    rw [Nat.testBit_lt_two_pow (i.isLt.trans_le upper)] at h;contradiction
  · intro h;exact ⟨⟨2^j,h⟩,Nat.testBit_two_pow_self⟩

theorem width_value {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} (B:GateMemory (p.values v) e D mem)
    (n j : Term d) (hi:n.eval v≤g) (hj:j.eval v<p.bound.eval v):
    (widthField p n j).Yields v mem ((endGates p).eval v) (decide (j.eval v<addressWidth (n.eval v))):=by
  rw [←width_test]
  apply some_fin n _ v mem _ (n.eval v) _ rfl
  intro t
  have s:g<p.bound.eval v:=B.size
  have r:=number_read (B.up t.val) j.up (last d)
    (by change j.up.eval (extend v t.val)<p.bound.up.eval (extend v t.val);simpa only [Term.lifted] using hj)
    (by change (last d).eval (extend v t.val)<p.bound.up.eval (extend v t.val)+p.bound.up.eval (extend v t.val);rw [last_value,Term.lifted];have :=t.isLt;omega)
  rw [Term.lifted,last_value,end_lift] at r;exact r

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.width_value

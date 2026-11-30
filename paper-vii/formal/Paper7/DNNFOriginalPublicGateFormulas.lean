import Paper7.DNNFOriginalPublicGateCases

/-! A single finite template produces the actual Boolean gate-field
formulas. Public bounds prevent out-of-range reads. All discarded high
bits are proved zero from the real gate index. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open SourceTape SourceTape.BagSource OrdinaryFile.Writer Origins.Operand

def Atom.map (f : α→β):Atom α→Atom β
  | .fixed b=>.fixed b | .kind k=>.kind k | .allowed=>.allowed | .label j=>.label (f j)
  | .direct z j=>.direct z (f j) | .follow s b j=>.follow s b (f j)
def Query.map (f : α→β):Query α→Query β
  | .nonConstant=>.nonConstant | .branch=>.branch | .flag=>.flag | .label j=>.label (f j) | .child s j=>.child s (f j)
def Decision.map (f : α→β):Decision α→Decision β
  | .read a=>.read (a.map f) | .choose g t e=>.choose (g.map f) (t.map f) (e.map f)
theorem map_template (f : α→β) (p : Part) (q : Query α):(template p q).map f=template p (q.map f):=by
  cases p <;> cases q <;> (try rename_i s j;cases s) <;> rfl

theorem map_value (f : α→β) (z : Atom β→Bool) (x : Decision α):(x.map f).value z=x.value (fun a=>z (a.map f)):=by
  induction x with
  | read=>rfl
  | choose g t e l r=>simp only [Decision.map,Decision.value,l,r]

def guarded (j width : Term d) (x : Formula d):Formula d:=whenLT j width x (.fixed false)

theorem guarded_value (j width : Term d) (A : Formula d) (v : Fin d→ℕ) (m : ℤ→Bool) (dst : ℕ) (b : Bool)
    (low:j.eval v<width.eval v→A.Yields v m dst b) (high:width.eval v≤j.eval v→b=false):
    (guarded j width A).Yields v m dst b:=by
  apply branch_yields
  · intro eq;change j.eval v+1-width.eval v=0 at eq;exact low (by omega)
  · intro ne;change j.eval v+1-width.eval v≠0 at ne
    rw [high (by omega)];exact fixed_yields ..

def readAtom (p : Ports (Term d)) (i k : Term d):Atom (Term d)→Formula d
  | .fixed b=>.fixed b | .kind z=>kind p i z | .allowed=>allowed p i k
  | .label j=>guarded j p.a (label p i j)
  | .direct z j=>guarded j p.bound (fixedBit p i k z j)
  | .follow s b j=>guarded j p.bound (follow p i k s b j)

theorem above_gate (P : RecordPlan Bool a w) (i : Fin P.layout.count) (k : Fin (2^w)) (q : Part) (j : ℕ)
    (high:P.layout.count*2^w*5≤j):addressBit i k q j=false:=by
  apply Nat.testBit_lt_two_pow
  exact ((addrCode P.layout.count w) (entry i k q)).isLt.trans_le (high.trans (Nat.lt_two_pow_self (n:=j)).le)

theorem read_atom {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (D:Data (p.values v) P mem)
    (i k : Term d) (t : Fin P.layout.count) (r : Fin (2^w)) (iv:i.eval v=t.val) (kv:k.eval v=r.val) (A : Atom (Term d)):
    (readAtom p i k A).Yields v mem (p.end_.eval v) (atomValue P t r (A.map (fun e=>e.eval v))):=by
  cases A with
  | fixed b=>exact fixed_yields ..
  | kind z=>exact kind_value D i t z iv
  | allowed=>exact allowed_value D i k t r iv kv
  | label j=>
    have ar:p.a.eval v=a:=D.arity
    apply guarded_value
    · intro h;rw [ar] at h
      change (label p i j).Yields v mem _ (if h:j.eval v<a then pins P (.label t ⟨j.eval v,h⟩) else false)
      rw [dif_pos h];exact label_value D i j t ⟨j.eval v,h⟩ iv rfl
    · intro h;rw [ar] at h
      change (if h:j.eval v<a then pins P (.label t ⟨j.eval v,h⟩) else false)=false
      exact dif_neg (Nat.not_lt_of_ge h)
  | direct z j=>
    apply guarded_value
    · exact fixed_value D i k j t r z iv kv
    · intro high;exact above_gate P t r z _ ((size_bounds D).2.2.2.2.le.trans high)
  | follow side b j=>
    apply guarded_value
    · exact follow_value D i k j t r side b iv kv
    · intro high
      change (pointer t r side b (j.eval v)).run (pins P) ()=false
      rw [pointer_reference];exact above_gate P _ _ _ _ ((size_bounds D).2.2.2.2.le.trans high)

def emitCell (p : Ports (Term d)) (i k : Term d) (z : Part) (q : Query (Term d)):Formula d:=(template z q).form (readAtom p i k)

theorem emits_cell {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (D:Data (p.values v) P mem)
    (i k : Term d) (t : Fin P.layout.count) (r : Fin (2^w)) (iv:i.eval v=t.val) (kv:k.eval v=r.val) (z : Part) (q : Query (Term d)):
    (emitCell p i k z q).Yields v mem (p.end_.eval v) ((template z (q.map (fun e=>e.eval v))).value (atomValue P t r)):=by
  rw [←map_template,map_value]
  exact (template z q).emits _ _ _ _ _ (read_atom D i k t r iv kv)

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.emits_cell

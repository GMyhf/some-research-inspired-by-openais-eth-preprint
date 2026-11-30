import Paper7.CircuitLanguageExplicitCircuit
import Paper7.CircuitLanguageResidueHeaders

/-! The same deterministic machine handles exact-length assignments and
the zero-padded witnesses used to count them. Each physical bit after
the declared assignment is checked in the padded mode. -/
namespace Paper7.CircuitLanguages.Preparation.ExplicitFile
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree ResidueVerdict

def heads (s : Shape (Term k)) (N : Term k):Formula k:=
  let l:=terms s
  let end_:=l.assignment.plus s.w
  Formula.allOf [ResidueHeaders.header (.constant 0) l.size,ResidueHeaders.header l.pins s.w,
    ResidueHeaders.header l.tag s.B,every (N.minus end_) (Formula.same false (.bit (end_.up.plus (ResidueSlices.index k))))]
def Flags (s : Shape ℕ) (N : ℕ) (m : ℤ→Bool):Prop:=
  let l:=layout s
  let end_:=l.assignment+s.w
  ResidueHeaders.Header m 0 l.size ∧ ResidueHeaders.Header m l.pins s.w ∧ ResidueHeaders.Header m l.tag s.B ∧
    ∀i<N-end_,m (end_+i:ℕ)=false

theorem head_value (s : Shape (Term k)) (N : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) :
    (heads s N).value v m=true ↔ Flags (s.values v) (N.eval v) m:=by
  simp only [heads,Formula.all_value,List.all_cons,List.all_nil,Bool.and_eq_true,and_true,ResidueHeaders.header_iff,
    every_iff,Formula.same_value,UniformTableau.bit_value,Term.minus,Term.plus,Term.eval,Bin.eval,Term.lifted,
    ResidueSlices.index,extend,Fin.lastCases_last,decide_eq_true_eq,size_value,pins_value,tag_value,assignment_value,Flags]
  rfl

theorem head_bound (s : Shape (Term k)) (N : Term k) (v : Fin k→ℕ)
    (cap : (terms s).assignment.eval v+s.w.eval v≤N.eval v) : (heads s N).safe v (N.eval v):=by
  let q:=s.values v
  let l:=layout q
  have area : l.assignment+q.w≤N.eval v:=by simpa only [assignment_value] using cap
  have room : l.size<N.eval v ∧ l.pins+q.w<N.eval v ∧ l.tag+q.B<N.eval v:=by
    dsimp only [l,layout,positions,id_eq] at area ⊢;omega
  apply (Formula.all_safe ..).mpr
  intro f hf;simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · apply ResidueHeaders.header_safe;change 0+_ < _;rw [size_value,Nat.zero_add];exact room.1
  · apply ResidueHeaders.header_safe;rw [pins_value];exact room.2.1
  · apply ResidueHeaders.header_safe;rw [tag_value];exact room.2.2
  · apply every_safe;intro i hi;apply same_safe
    change (((terms s).assignment.plus s.w).up.plus (ResidueSlices.index k)).eval (extend v i)<N.eval v
    simp only [Term.plus,Term.eval,Bin.eval,Term.lifted,ResidueSlices.index,extend,Fin.lastCases_last]
    change i<N.eval v-((terms s).assignment.eval v+s.w.eval v) at hi;omega

def tests (s : Shape (Term k)) (N b : Term k):Family k:=
  let l:=terms s
  let a:=next b
  let z:=next a
  both b ((heads s N).source b)
    (both a (ResidueDeclared.code N s.w l.inputs s.B a)
      (both z (ResidueDeclared.code N s.g l.gates s.B z) (circuit s (next z))))
def accepted (s : Shape ℕ) (N : ℕ) (m : ℤ→Bool):Prop:=
  let l:=layout s
  Flags s N m ∧ ResidueSlices.number m l.inputs s.B=s.w ∧ ResidueSlices.number m l.gates s.B=s.g ∧ answer s m=true

def candidate (exactly : Bool) (s : Shape (Term k)) (N b : Term k):Family k:=
  let end_:=(terms s).assignment.plus s.w
  .branch (if exactly then end_ else end_.minus N) (if exactly then N else .constant 0) (tests s N b) (put b false)
def Fit (exactly : Bool) (s : Shape ℕ) (N : ℕ):Prop:=
  let end_:=(layout s).assignment+s.w
  if exactly then end_=N else end_≤N

theorem testing (s : Shape (Term k)) (N b : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (cap : (terms s).assignment.eval v+s.w.eval v≤N.eval v) (room : N.eval v≤b.eval v):
    ∃bit,Works (N.eval v) (tests s N b) b v m bit ∧ (bit=true ↔ accepted (s.values v) (N.eval v) m):=by
  let q:=s.values v
  let L:=layout q
  have area : L.assignment+q.w≤N.eval v:=by simpa only [assignment_value] using cap
  have bounds : L.inputs+q.B≤N.eval v ∧ L.gates+q.B≤N.eval v ∧ q.w≤N.eval v ∧ q.g≤N.eval v:=by
    have count:q.g≤q.g*(6+2*q.B):=Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [L,layout,positions,id_eq] at area ⊢;omega
  let l:=terms s
  let u:=next b
  let z:=next u
  let t:=next z
  have ru : N.eval v≤u.eval v:=room.trans (Nat.le_add_right ..)
  have rz : N.eval v≤z.eval v:=ru.trans (Nat.le_add_right ..)
  have rt : N.eval v≤t.eval v:=rz.trans (Nat.le_add_right ..)
  refine ⟨_,conjunction _ b v m room _ _ _ _ (formula _ _ _ _ _ (head_bound s N v cap) room)
    (conjunction _ u v m ru _ _ _ _ (ResidueDeclared.result N s.w l.inputs s.B u v m (by rw [inputs_value];exact bounds.1) bounds.2.2.1 ru)
      (conjunction _ z v m rz _ _ _ _ (ResidueDeclared.result N s.g l.gates s.B z v m (by rw [gates_value];exact bounds.2.1) bounds.2.2.2 rz)
        (actual s N t v m cap rt))),?_⟩
  simp only [l,Bool.and_eq_true,head_value,decide_eq_true_eq,inputs_value,gates_value,accepted];rfl

end Paper7.CircuitLanguages.Preparation.ExplicitFile
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitFile.testing


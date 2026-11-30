import Paper7.CircuitLanguageResidueOperands
import Paper7.CircuitLanguageResidueReadback

/-! Compose four actual raw-input field reads with the widened
sum-product and four unsigned comparisons, and return one physical
predicate bit without changing the protected prefix. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueRaw
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open ResidueOperands ResidueVerdict

def wide (s : Term k):=((Term.constant 2).times s).plus (.constant 1)
theorem wide_value (s : Term k) (v : Fin k→ℕ):(wide s).eval v=ResidueCertificate.width (s.eval v):=by
  simp only [wide,Term.plus,Term.eval,Bin.eval,Term.times_value,ResidueCertificate.width]
def fields (p z r y : ResidueOperands.Field k):List (ResidueOperands.Field k):=[p,z,r,y,.one]
def code (p z r y : ResidueOperands.Field k) (s b : Term k) :Family k:=
  let w:=wide s
  let d:=next b
  copyBack (.seq (pack w d (fields p z r y)) (ResiduePlacement.shift (ResidueArithmetic.checkFamily w) d))
    (d.plus (ResidueArithmetic.last_ w)) b

theorem slice (a j w : ℕ) (m : ℤ→Bool) :
    view (ResiduePlacement.suffix a m) j w=view m (a+j) w:=by
  simp only [view_ofFn,ResiduePlacement.suffix,Nat.cast_add,add_assoc]
theorem result (p z r y : ResidueOperands.Field k) (s b : Term k) (v : Fin k→ℕ) (raw : ℤ→Bool)
    (fit : s.eval v≤b.eval v) (bounds : ∀f∈[p,z,r,y],f.valid v (s.eval v) ∧ f.value v raw<2^(s.eval v)):
    Works (s.eval v) (code p z r y s b) b v raw
      (decide (1<p.value v raw ∧ r.value v raw<p.value v raw ∧ p.value v raw*z.value v raw+r.value v raw=y.value v raw)):=by
  let S:=s.eval v
  let W:=ResidueCertificate.width S
  let D:=(next b).eval v
  let fs:=fields p z r y
  let w:=wide s
  have we:w.eval v=W:=wide_value s v
  have fitD : S≤D:=fit.trans (Nat.le_add_right ..)
  have good : ∀f∈fs,f.valid v S:=by
    intro f mem;by_cases one:f=ResidueOperands.Field.one
    · subst f;trivial
    · exact (bounds _ (by simpa [fs,fields,one] using mem)).1
  apply back;intro m same
  let A:=rows 0 m ((pack w (next b) fs).rows v)
  let M:=ResiduePlacement.suffix D A
  obtain ⟨got,saved⟩:=packed fs w (next b) v m raw S good fitD same
  have loaded (i : Fin fs.length) :
      view M (i.val*W) W=BitStream.low W ((fs.get i).value v raw) []:=by
    rw [show view M (i.val*W) W=view A (D+i.val*W) W from slice ..]
    simpa only [we] using got i
  have inputs : ResidueArithmetic.Loaded M W (p.value v raw) (z.value v raw) (r.value v raw) (y.value v raw):=by
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [Fin.val_zero,Nat.zero_mul] using (loaded (0:Fin 5))
    · simpa only [Fin.val_one,Nat.one_mul] using (loaded (1:Fin 5))
    · exact loaded (2:Fin 5)
    · exact loaded (3:Fin 5)
    · exact loaded (4:Fin 5)
  obtain ⟨mapped,prefix_⟩:=ResiduePlacement.computed (ResidueArithmetic.checkFamily w) (next b) v A
  have test:=ResidueArithmetic.correct S (p.value v raw) (z.value v raw) (r.value v raw) (y.value v raw) M
    (bounds p (by simp)).2 (bounds z (by simp)).2 (bounds r (by simp)).2 (bounds y (by simp)).2 inputs
  have out_ : (ResidueArithmetic.last_ w).eval v=ResidueArithmetic.stop W:=by
    simp only [ResidueArithmetic.last_,ResidueArithmetic.total,ResidueArithmetic.prod,acc_term,ResidueArithmetic.start,
      Term.plus,Term.eval,Bin.eval,Term.times_value,we,ResidueArithmetic.stop,ResidueArithmetic.sumCell,ResidueArithmetic.productCell,ResidueArithmetic.base]
  have actual_:=mapped (ResidueArithmetic.stop W)
  rw [ResidueArithmetic.family_rows,we] at actual_
  simp only [Family.rows,rows_append]
  constructor
  · change rows 0 A ((ResiduePlacement.shift (ResidueArithmetic.checkFamily w) (next b)).rows v) (D+(ResidueArithmetic.last_ w).eval v:ℕ)=_
    rw [out_,actual_];apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq];exact test
  · intro i low
    have before:i<D:=by change i<b.eval v+1;omega
    exact (prefix_ i before).trans (saved i before)

end Paper7.CircuitLanguages.Preparation.ResidueRaw
#print axioms Paper7.CircuitLanguages.Preparation.ResidueRaw.result


import Paper7.WilliamsIKWProtocolCompact
import Paper7.WilliamsIKWProtocolProduct

/-! Ordinary weighted evaluation of the canonical signed occurrence file.
Every variable name is read from its binary field, both signs are applied
arithmetically, and the two products range over the occupied file rows. -/
noncomputable section
namespace Paper7.WilliamsIKW.SumCheck.Compact
open NativeDfsControl NativeDfsControl.Files NativeValueOracle MainUniform MainUniform.Numbers MainUniform.SumDispatch
open DefinitionalCNF
structure Point where
  q : CNFPad.Job
  w : ℕ
  positive : 0<w
  xs : Fin q.n→ℤ
namespace Point
def bank (p : Point) := Words.bank p.w p.q.n (Words.expansion p.xs)
def file (p : Point) : Files.Word := Files.pair (tally p.w) (Files.pair (CNFPad.raw p.q) p.bank)
def opposite {n : ℕ} (xs : Fin n→ℤ) (l : Literal (Fin n)) : ℤ := if l.2 then 1-xs l.1 else xs l.1
def lost {n : ℕ} (xs : Fin n→ℤ) (c : Clause (Fin n)) : ℤ := (c.map (opposite xs)).prod
def factor {n : ℕ} (xs : Fin n→ℤ) (c : Clause (Fin n)) : ℤ := 1-lost xs c
def score (p : Point) := (p.q.F.map (factor p.xs)).prod

theorem in_var {n : ℕ} (xs : Fin n→ℤ) (i : Fin n) : (List.ofFn xs)[i.val]?.getD 0=xs i := by
  simp only [List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]
theorem at_literal {n : ℕ} (xs : Fin n→ℤ) (l : Literal (Fin n)) :
    (neg (literal Fin.val l)).at_ (List.ofFn xs)=opposite xs l := by
  rcases l with ⟨i,b⟩; cases b
  · change 1-(1-(List.ofFn xs)[i.val]?.getD 0)=xs i;rw [in_var];ring
  · change 1-(List.ofFn xs)[i.val]?.getD 0=1-xs i;rw [in_var]
theorem at_clause {n : ℕ} (xs : Fin n→ℤ) (c : Clause (Fin n)) :
    (falsifier Fin.val c).at_ (List.ofFn xs)=lost xs c := by
  induction c with
  | nil=>rfl
  | cons l c ih=>exact congrArg₂ (·*·) (at_literal xs l) ih
theorem at_formula {n : ℕ} (xs : Fin n→ℤ) (f : CNF (Fin n)) :
    (clauses_ Fin.val f).at_ (List.ofFn xs)=(f.map (factor xs)).prod := by
  induction f with
  | nil=>rfl
  | cons c f ih=>exact congrArg₂ (·*·) (congrArg (fun z:ℤ=>1-z) (at_clause xs c)) ih

abbrev Row := (p:Point)×Fin p.q.m
def rowFile : Row→Files.Word := key file
def rowAddress (r : Row) : CNFPad.Row := ⟨r.1.q,r.2⟩
abbrev Lit := (r:Row)×Fin (rowAddress r).length
def litFile : Lit→Files.Word := key rowFile
def litAddress (i : Lit) : CNFPad.Lit := ⟨rowAddress i.1,i.2⟩
theorem fields : Computes file (CNFPad.raw∘q) := (copy file).computes.second.first
theorem atRow : Computes rowFile (CNFPad.source∘rowAddress) :=
  (((copy rowFile).computes.first).then_ (fields.reindex Sigma.fst)).both (copy rowFile).computes.second
theorem atLit : Computes litFile (CNFPad.literalSource∘litAddress) :=
  (((copy litFile).computes.first).then_ (atRow.reindex Sigma.fst)).both (copy litFile).computes.second
theorem variable_count : N file (fun p=>p.q.n) := by
  have data_ : Computes file bank := (copy file).computes.second.second
  have w : N file Point.w := (copy file).computes.first
  apply (quot (Capped.totalize data_).length_.computes w (fun p=>p.positive)).congr
  intro p; change tally (p.bank.length/p.w)=tally p.q.n
  rw [bank,Words.size,Nat.mul_div_cancel _ p.positive]

theorem literal_word : Words.Out litFile (fun i=>i.1.1.w) (fun i=>opposite i.1.1.xs (litAddress i).value) := by
  let old := fun i:Lit=>i.1.1
  let name := fun i:Lit=>(litAddress i).value.1
  have raw : Computes litFile (file∘old) := (copy litFile).computes.first.first
  have width : N litFile (fun i=>i.1.1.w) := raw.first
  have n := raw.then_ (variable_count.reindex old)
  have code := Capped.totalize (atLit.then_ (CNFPad.name_file.computes.reindex litAddress))
  have idx (i:Lit) : NativeValueOracle.BinaryIndex.value (CircuitEncoding.Code.field (old i).q.b (name i).val)=(name i).val :=
    NativeValueOracle.BinaryIndex.field_val _ _ ((name i).isLt.trans ((Nat.le_add_right _ _).trans_lt (CNFPad.old_range (old i).q)))
  have pos := CNFPad.bounded_number litFile _ (fun i=>(old i).q.n) code (Capped.totalize n) (fun i => (idx i).le.trans (name i).isLt.le)
  have number : N litFile (fun i=>(name i).val) := pos.computes.congr (fun i=>congrArg tally (idx i))
  have entry := Words.read litFile (fun i=>(old i).w) (fun i=>(old i).q.n) (fun i=>(old i).xs) name width number raw.second.second
  have one : Words.Out litFile (fun i=>(old i).w) (fun _=>1) := Words.nat_word _ _ (fun _=>1)
    (fun i=>Nat.pow_le_pow_right (by decide:0<2) (old i).positive) width (const _ 1)
  have inv := Words.arithmetic _ _ _ _ .sub one entry
  have flag := atLit.then_ (CNFPad.sign_file.computes.reindex litAddress)
  apply (Loops.choose flag inv entry).congr
  intro i; dsimp only [old,name,opposite,Words.operation,Function.comp_apply]
  cases (litAddress i).value.2 <;>rfl

theorem clause_word : Words.Out rowFile (fun r=>r.1.w) (fun r=>factor r.1.xs (r.1.q.F.get r.2)) := by
  let w:=fun r:Row=>r.1.w
  have width : N rowFile w := (copy rowFile).computes.first.first
  have pieces := atRow.then_ (CNFPad.arity_file.computes.reindex rowAddress)
  have mul_ := product_file (fun r:Row=>fun j:Fin (rowAddress r).length=>opposite r.1.xs (litAddress ⟨r,j⟩).value)
    width (fun r=>r.1.positive) pieces literal_word
  have one : Words.Out rowFile w (fun _=>1) := Words.nat_word _ _ (fun _=>1)
    (fun r=>Nat.pow_le_pow_right (by decide:0<2) r.1.positive) width (const _ 1)
  apply (Words.arithmetic _ _ _ _ .sub one mul_).congr
  intro r
  have eq_ := listed_product (r.1.q.F.get r.2) (opposite r.1.xs)
  exact congrArg (fun z:ℤ=>NativeBinary.encode (w r) ((1-z:ℤ):FinitePrecision.Word (w r))) eq_

theorem evaluated : Words.Out file Point.w (fun p=>(expr p.q).at_ (List.ofFn p.xs)) := by
  have n:=fields.then_ (CNFPad.count_file.computes.reindex q)
  have all_:=product_file (fun p:Point=>fun i:Fin p.q.m=>factor p.xs (p.q.F.get i)) (copy file).computes.first
    (fun p=>p.positive) n clause_word
  apply all_.congr;intro p
  exact congrArg (fun z:ℤ=>NativeBinary.encode p.w (z:FinitePrecision.Word p.w))
    ((listed_product p.q.F (factor p.xs)).trans (at_formula p.xs p.q.F).symm)
end Point
end Paper7.WilliamsIKW.SumCheck.Compact
#print axioms Paper7.WilliamsIKW.SumCheck.Compact.Point.evaluated

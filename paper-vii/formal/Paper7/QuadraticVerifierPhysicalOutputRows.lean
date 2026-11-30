import Paper7.QuadraticVerifierPhysicalOutputFormat
import Paper7.CircuitLanguageExactWidthCNFPrinter

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Layout
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid
open CircuitLanguages CircuitLanguages.Relativized CircuitLanguages.Preparation.CountCompiler
open CompactOutput QuerySegments WitnessFields

def go (N S p : Term k):Formula k:=.bit (flagsT N S p)
def bad (N S p : Term k):Formula k:=Formula.binary Bool.or (go N S p) (.bit ((flagsT N S p).plus (.constant 1)))
theorem go_value (N S p : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):(go N S p).value v m=running m (N.eval v) (S.eval v) (p.eval v):=by
  simp only [go,running,UniformTableau.bit_value,flags_eq]
theorem bad_value (N S p : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):(bad N S p).value v m=rejected m (N.eval v) (S.eval v) (p.eval v):=by
  simp only [bad,rejected,Formula.binary_value,go_value,UniformTableau.bit_value,Term.plus,Term.eval,Bin.eval,flags_eq]

def terminal (N S p : Term k):Formula k:=
  let previous:=Formula.any p (Formula.same false (go N.up S.up (last k)))
  let here:=Formula.branch p N (.fixed true) (Formula.same false (go N S p))
  Formula.binary (fun x y=>x && !y) here previous

theorem terminal_value (N S p : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound:p.eval v≤N.eval v):
    (terminal N S p).value v m=true↔p.eval v=actualStage m (N.eval v) (S.eval v):=by
  rw [terminal,Formula.binary_value,UniformTableau.branch_value]
  change _ ↔p.eval v=endAt _ _ _
  rw [←end_iff _ _ _ bound]
  simp only [Formula.same_value,go_value,Formula.any_value,List.any_eq_false,List.mem_range,
    Term.lifted,last_at,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  by_cases eq:p.eval v=N.eval v <;>simp [eq,Formula.value,Formula.tree,Expr.value]

def selectedData (N S p row : Term k):=Formula.bit ((flagsT N S p).plus (row.plus (.constant 2)))
def numeral (N S p r j : Term k):Slot k:=
  let D:=N.minus p;let e:=lastBank D S (gaussT N S p)
  WitnessRows.slot (append (lit [true]) (Exhaust.rawField (rowAt D e r) (widthT D))) j
theorem numeral_value (N S p r j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (numeral N S p r j).see v m=(true::rowWord m (N.eval v) (S.eval v) (p.eval v) (N.eval v-p.eval v) (r.eval v))[j.eval v]?:=by
  let D:=N.minus p;let e:=lastBank D S (gaussT N S p)
  let n:=N.eval v;let s:=S.eval v;let t:=p.eval v;let d:=n-t
  have dim:D.eval v=d:=rfl
  have start:(rowAt D e r).eval v=result n s t d+r.eval v*polyCells d:=by
    rw [row_value,dim,lastBank_eq,dim,gauss_eq];rfl
  have raw:Fits (Exhaust.rawField (rowAt D e r) (widthT D)) v m (rowWord m n s t d (r.eval v)):=by
    constructor
    · change (widthT D).eval v=(List.ofFn _).length;rw [List.length_ofFn,width_value,dim]
    · intro i hi;change m ((rowAt D e r).eval v+i.eval v:ℕ)=_
      simp only [start,rowWord,List.getElem_ofFn]
  exact WitnessRows.slot_value _ _ v m (appended (literal [true] v m) raw) j

def first (N S p j : Term k):Slot k:=singleton_ j (Formula.binary (fun a _=>!a) (bad N S p) (.fixed false))
def widthField (N p j : Term k):Slot k:=WitnessRows.slot (WitnessFields.append (WitnessFields.fill (N.minus p) true) (lit [false])) j
theorem width_field (N p j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (widthField N p j).see v m=(Fields.unary (N.eval v-p.eval v))[j.eval v]?:=
  WitnessRows.slot_value _ _ v m (appended (filled (N.minus p) true v m) (literal [false] v m)) j

def tailRow (N S p r j : Term k):Slot k:=
  WitnessRows.before r S (CompactOutput.choose (selectedData N S p r) (numeral N S p r j) skip)
    (branch r S (singleton_ j (.fixed false)) skip)
def row (N S p r j : Term k):Slot k:=
  branch r (.constant 0) (first N S p j) (CompactOutput.choose (bad N S p) skip
    (branch r (.constant 1) (widthField N p j) (tailRow N S p (r.minus (.constant 2)) j)))

theorem one_bit (x : Bool) (j : ℕ):[x][j]?=(if j=0 then some x else none):=by cases j <;>rfl

theorem selected_data (N S p r : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (selectedData N S p r).value v m=wanted m (N.eval v) (S.eval v) (p.eval v) (r.eval v):=by
  simp only [selectedData,UniformTableau.bit_value,Term.plus,Term.eval,Bin.eval,flags_eq,wanted]

theorem tail_bytes (N S p r j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (tailRow N S p r j).see v m=(if r.eval v<S.eval v then
      if wanted m (N.eval v) (S.eval v) (p.eval v) (r.eval v) then true::rowWord m (N.eval v) (S.eval v) (p.eval v) (N.eval v-p.eval v) (r.eval v) else []
      else if r.eval v=S.eval v then [false] else [])[j.eval v]?:=by
  rw [tailRow,WitnessRows.before_value]
  by_cases h:r.eval v<S.eval v
  · rw [if_pos h,if_pos h,see_choose,selected_data,numeral_value,see_skip]
    cases wanted m (N.eval v) (S.eval v) (p.eval v) (r.eval v) <;>rfl
  · rw [if_neg h,if_neg h,see_branch]
    by_cases eq:r.eval v=S.eval v
    · rw [if_pos eq,if_pos eq,see_single,one_bit];rfl
    · rw [if_neg eq,if_neg eq];rfl

theorem row_bytes (N S p r j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (row N S p r j).see v m=(group m (N.eval v) (S.eval v) (p.eval v) (N.eval v-p.eval v) (r.eval v))[j.eval v]?:=by
  let b:=rejected m (N.eval v) (S.eval v) (p.eval v)
  by_cases first_:r.eval v=0
  · simp only [row,see_branch,Term.eval,first_,if_true,first,see_single,Formula.binary_value,bad_value,group,one_bit]
  · rw [row,see_branch]
    change (if r.eval v=0 then _ else _)=_
    rw [if_neg first_,see_choose,bad_value,see_skip,see_branch]
    change (if b then none else if r.eval v=1 then _ else _)=_
    by_cases one:r.eval v=1
    · rw [if_pos one,width_field,one]
      change (if b then none else _)=(if b then [] else _)[j.eval v]?
      cases b <;>rfl
    · obtain ⟨i,eq⟩:∃i,r.eval v=i+2:=⟨r.eval v-2,by omega⟩
      have minus:(r.minus (.constant 2)).eval v=i:=by change r.eval v-2=i;omega
      rw [if_neg one,tail_bytes,minus,eq]
      dsimp only [group]
      change (if b then none else _)=(if b then [] else _)[j.eval v]?
      cases b <;>rfl

end Paper7.QuadraticVerifier.RankReduction.Physical.Layout
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Layout.row_bytes


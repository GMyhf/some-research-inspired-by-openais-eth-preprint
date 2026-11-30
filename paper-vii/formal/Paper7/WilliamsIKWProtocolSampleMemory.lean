import Paper7.WilliamsIKWProtocolCompactScore
import Paper7.WilliamsIKWValueNat
import Paper7.MainUniformRecordBatch

/-! Boolean enumeration in the actual binary address order and the exact
fixed-width array spelling used by the integer point evaluator. -/
noncomputable section
namespace Paper7.WilliamsIKW.SumCheck.Sample
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform MainUniform.Numbers MainUniform.SumDispatch
open DefinitionalCNF NativeValueOracle
theorem assignments (k : ℕ) (f : List Bool→ℤ) : cube k f=∑a:Fin k→Bool,f (List.ofFn a) := by
  induction k generalizing f with
  | zero => simp [cube]
  | succ k ih =>
    rw [cube,ih,ih,←(Fin.consEquiv (fun _:Fin (k+1)=>Bool)).sum_comp (fun a=>f (List.ofFn a)),Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [Fin.consEquiv_apply,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
    ring
theorem indexed (k : ℕ) (f : List Bool→ℤ) :
    cube k f=∑i:Fin (2^k),f (CircuitEncoding.Code.field k i.val) := by
  rw [assignments,←(Residues.cubeEnum k).sum_comp (fun a=>f (List.ofFn a))];rfl

def bytes (w : ℕ) (xs : List ℤ) : Files.Word := xs.flatMap (fun z:ℤ=>encode w (z:FinitePrecision.Word w))
def leading (xs : List ℤ) (n : ℕ) (i : Fin n) := xs[i.val]?.getD 0
theorem bank (w n : ℕ) (v : Fin n→ℤ) : Words.bank w n (Words.expansion v)=bytes w (List.ofFn v) := by
  simp only [bytes,Words.bank,NativeMoment.blocks,←List.map_coe_finRange,List.flatMap_map,List.ofFn_eq_map]
  apply List.flatMap_congr;intro i _;rw [Words.expanded]
theorem size (w : ℕ) (xs : List ℤ) : (bytes w xs).length=xs.length*w := by
  induction xs with
  | nil => simp [bytes]
  | cons z xs ih =>
    change (encode w (z:FinitePrecision.Word w)++bytes w xs).length=_
    rw [List.length_append,encode_length,ih,List.length_cons,Nat.succ_mul,Nat.add_comm w]
theorem first (xs : List ℤ) (n : ℕ) (room:n≤xs.length) : List.ofFn (leading xs n)=xs.take n := by
  apply List.ext_getElem
  · simp [room]
  · intro j hj hk;rw [List.getElem_ofFn,List.getElem_take]
    unfold leading
    rw [List.length_ofFn] at hj
    rw [List.getElem?_eq_getElem (hj.trans_le room)];rfl
theorem cut (xs : List ℤ) (n w : ℕ) (room:n≤xs.length) :
    (bytes w xs).take (n*w)=Words.bank w n (Words.expansion (leading xs n)) := by
  rw [bank,first xs n room]
  have split : bytes w xs=bytes w (xs.take n)++bytes w (xs.drop n) := by
    simpa only [bytes,List.flatMap_append] using congrArg (bytes w) (List.take_append_drop n xs).symm
  have count : (bytes w (xs.take n)).length=n*w := by rw [size,List.length_take,min_eq_left room]
  rw [split,←count,List.take_left]

theorem literal_congr {I : Type} (idx:I→ℕ) (l:Literal I) (x y:List ℤ)
    (same : ∀i,x[idx i]?.getD 0=y[idx i]?.getD 0) : (literal idx l).at_ x=(literal idx l).at_ y := by
  rcases l with ⟨i,b⟩;cases b
  · exact congrArg (fun z:ℤ=>1-z) (same i)
  · exact same i
theorem factor_congr {I : Type} (idx:I→ℕ) (c:Clause I) (x y:List ℤ)
    (same : ∀i,x[idx i]?.getD 0=y[idx i]?.getD 0) : (falsifier idx c).at_ x=(falsifier idx c).at_ y := by
  induction c with
  | nil=>rfl
  | cons l c ih=>exact congrArg₂ (·*·) (congrArg (fun z:ℤ=>1-z) (literal_congr idx l x y same)) ih
theorem eval_congr {I : Type} (idx:I→ℕ) (f:CNF I) (x y:List ℤ)
    (same : ∀i,x[idx i]?.getD 0=y[idx i]?.getD 0) : (clauses_ idx f).at_ x=(clauses_ idx f).at_ y := by
  induction f with
  | nil=>rfl
  | cons c f ih=>exact congrArg₂ (·*·) (congrArg (fun z:ℤ=>1-z) (factor_congr idx c x y same)) ih

theorem point_eq (q : CNFPad.Job) (xs : List ℤ) : (Compact.expr q).at_ (List.ofFn (leading xs q.n))=(Compact.expr q).at_ xs :=
  eval_congr Fin.val q.F _ _ (fun i=>Compact.Point.in_var _ i)

theorem binary {α : Type} {s : α→Files.Word} {n w : α→ℕ} (digits : (x:α)→Fin (n x)→Bool)
    (ww:N s w) (nn:N s n) (pos:∀x,0<w x) (data_:Computes s (fun x=>List.ofFn (digits x))) :
    Computes s (fun x=>bytes (w x) ((List.ofFn (digits x)).map bit)) := by
  let rows:=key s (n:=n)
  have old:=source s n
  have width:=old.then_ (ww.reindex Sigma.fst)
  have flag:=FilterRank.bit_ rows (n∘Sigma.fst) (fun i=>digits i.1) Sigma.snd (old.then_ (data_.reindex Sigma.fst)) (SumDispatch.ordinal s n)
  have one : Words.Out rows (w∘Sigma.fst) (fun _=>1) := Words.nat_word _ _ (fun _=>1)
    (fun i=>Nat.pow_le_pow_right (by decide:0<2) (pos i.1)) width (const _ 1)
  have zero : Words.Out rows (w∘Sigma.fst) (fun _=>0) := Words.nat_word _ _ (fun _=>0)
    (fun _=>Nat.two_pow_pos _) width (const _ 0)
  have cell : Words.Out rows (w∘Sigma.fst) (fun i=>bit (digits i.1 i.2)) := by
    apply (Loops.choose flag one zero).congr;intro i;dsimp only [Function.comp_apply,bit];cases digits i.1 i.2 <;>rfl
  apply (Records.joined_ s n (fun x i=>encode (w x) (bit (digits x i):FinitePrecision.Word (w x))) nn cell).congr
  intro x;simp only [bytes,List.flatMap_def,List.map_ofFn,Function.comp_def]
end Paper7.WilliamsIKW.SumCheck.Sample
#print axioms Paper7.WilliamsIKW.SumCheck.Sample.indexed
#print axioms Paper7.WilliamsIKW.SumCheck.Sample.binary

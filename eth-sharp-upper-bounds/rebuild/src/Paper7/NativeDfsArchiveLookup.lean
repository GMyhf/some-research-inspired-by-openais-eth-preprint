import Paper7.NativeDfsArchiveKeys
/-! Locate a retained creation frame in a flat append-only archive:
compute the number of rows from the measured block length, compare
each full binary key and emit its matching payload cells in order. -/
noncomputable section
namespace Paper7.NativeDfsControl.Archive
open NativeDfsControl.Files NativeDfsControl.Parts NativeDfsNetwork.Directory.Creation.Assemble
open NativeMoment NativeBinary NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation
open scoped Classical
attribute [local instance] Classical.propDecidable

structure Query where
  width:ℕ
  n:ℕ
  key:Fin width→Bool
  label:ℕ→Fin width→Bool
  value:ℕ→Bool

def Query.row (q:Query) (j:ℕ):List Bool:=List.ofFn (q.label j)++[q.value j]
def Query.bank (q:Query):List Bool:=blocks q.n q.row
def Query.file (q:Query):List Bool:=pair (List.ofFn q.key) q.bank
def Query.hit (q:Query) (j:ℕ):List Bool:=if q.key=q.label j then [q.value j] else []
def Query.answer (q:Query):List Bool:=(List.range q.n).flatMap q.hit

theorem row_size (q:Query) (j:ℕ):(q.row j).length=q.width+1:=by simp [Query.row]
theorem bank_size (q:Query):q.bank.length=q.n*(q.width+1):=blocks_length _ _ _ (row_size q)

def stride (key:Span k):Term k:=key.size.plus (.constant 1)
def position (a b i:Term k):Term k:=a.plus (b.times i)
def field (key bank:Span k) (j:Term k):Plan k:=
  let a:=position bank.start (stride key) j
  .guard_ (equal key.size key.start a) (put (.read (a.plus key.size)))
def count (key bank:Span k):Plan k:=
  let exact_:Rel (k+1):=.pure_ (.eq ((stride key).up.times index) bank.size.up)
  select_ exact_ (times index (field key.up.up bank.up.up index))

theorem one (q:Query) (key bank:Span k) (j:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (U C:ℕ)
    (left:Has key v m C (List.ofFn q.key)) (data:Has bank v m C q.bank) (inside:j.eval v<q.n):
    text_ U m C (field key bank j) v=q.hit (j.eval v):=by
  let i:=j.eval v;let a:=position bank.start (stride key) j
  have w:key.size.eval v=q.width:=left.length_.trans List.length_ofFn
  have at_:a.eval v=bank.start.eval v+(q.width+1)*i:=by rw [show a=position bank.start (stride key) j from rfl,position,Term.plus,Term.eval,Bin.eval,Term.times_value];change _+(key.size.eval v+1)*i=_;rw [w]
  have row:=blocks_field (q.width+1) q.n (bank.start.eval v) i q.row (row_size q) m inside data.view_
  have source_:view m (a.eval v) (q.row i).length=q.row i:=by rw [row_size,at_];exact row
  obtain ⟨tag,last⟩:=view_split m (a.eval v) (List.ofFn (q.label i)) [q.value i] source_
  rw [List.length_ofFn] at tag last
  have end_:bank.start.eval v+q.n*(q.width+1)≤C:=by simpa only [bank_size] using data.room
  have fits:(q.width+1)*(i+1)≤(q.width+1)*q.n:=Nat.mul_le_mul_left _ inside
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (q.width+1) q.n] at fits
  have addr:a.eval v+q.width<C:=by omega
  have match_: (equal key.size key.start a).holds v m C ↔ q.key=q.label i:=
    equal_ _ _ _ _ _ _ _ _ _ w (by simpa only [List.length_ofFn] using left.room) (by omega)
      (by simpa only [List.length_ofFn] using left.view_) tag
  have b:m (a.eval v+q.width:ℕ)=q.value i:=List.cons.inj last|>.1
  have read_:(Rel.read (a.plus key.size)).holds v m C↔q.value i=true:=by
    change (a.eval v+key.size.eval v<C ∧ m (a.eval v+key.size.eval v:ℕ)=true)↔_
    rw [w,and_iff_right addr,b]
  change (if (equal key.size key.start a).holds v m C then text_ U m C (put (.read (a.plus key.size))) v else [])=q.hit i
  by_cases h:q.key=q.label i
  · rw [if_pos (match_.mpr h),one_,Query.hit,if_pos h]
    exact congrArg (fun z=>[z]) (determined (q.value i) _ read_)
  · rw [if_neg (fun p=>h (match_.mp p)),Query.hit,if_neg h]

theorem scanned (q:Query) (key bank:Span k) (v:Fin k→ℕ) (m:ℤ→Bool) (U C:ℕ)
    (left:Has key v m C (List.ofFn q.key)) (data:Has bank v m C q.bank) (small:q.n<U):
    text_ U m C (count key bank) v=q.answer:=by
  let r:Rel (k+1):=.pure_ (.eq ((stride key).up.times index) bank.size.up)
  let body:=times index (field key.up.up bank.up.up index)
  have stride_: (stride key).eval v=q.width+1:=by change key.size.eval v+1=_;rw [left.length_,List.length_ofFn]
  have exact_ (j:ℕ) (_:j<U):r.holds (extend v j) m C↔j=q.n:=by
    change ((stride key).up.times index).eval _=bank.size.up.eval _↔_
    rw [Term.times_value,Term.lifted,Term.lifted,index_value,stride_,data.length_,bank_size,Nat.mul_comm q.n]
    exact Nat.mul_right_inj (Nat.succ_ne_zero _)
  have find:=selected_ r body U m C q.n v small exact_
  apply find.trans
  rw [show body=times index (field key.up.up bank.up.up index) from rfl,repeat_ _ _ _ _ _ _ (by rw [index_value];omega),index_value]
  apply List.flatMap_congr;intro i hi
  have first:Has key.up.up (extend (extend v q.n) i) m C (List.ofFn q.key):=(left.lift q.n).lift i
  have second:Has bank.up.up (extend (extend v q.n) i) m C q.bank:=(data.lift q.n).lift i
  have idx:index.eval (extend (extend v q.n) i)=i:=index_value ..
  simpa only [idx] using one q key.up.up bank.up.up index _ m U C first second (by rw [idx];exact List.mem_range.mp hi)

theorem lookup:Prints Query.file Query.answer:=by
  apply primitive _ _ (tagged source (count (first source) (second source)));intro q
  let x:=q.file;let n:=x.length
  have parts:=pair_within (original x) (n+1) (n+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) (count (first source) (second source))
  have nbank:q.n≤q.bank.length:=by rw [bank_size];exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
  apply parts.1.trans;exact scanned q _ _ _ _ _ _ (parts.2.1.raise (Nat.le_succ _)) (parts.2.2.raise (Nat.le_succ _)) (by have r:=parts.2.2.room;omega)
end Paper7.NativeDfsControl.Archive
#print axioms Paper7.NativeDfsControl.Archive.lookup

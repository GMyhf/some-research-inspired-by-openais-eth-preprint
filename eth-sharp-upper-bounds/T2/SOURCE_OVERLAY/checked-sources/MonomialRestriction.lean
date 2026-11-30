import MonomialScan

/-! Filter each monomial to the selected incidences. The screen and
projection read the original tape bits; no renamed monomial or
restriction predicate is advice. The resulting rows occur in their
original list order, including duplicate rows. -/
noncomputable section
namespace SharpETH.Compact.MonomialRestriction
open Paper7
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Parts NativeDfsControl.Archive
open NativeDfsNetwork.Directory.Creation.Assemble NativeDfsLeaf
open NativeMoment NativeBinary NativePhysicalSlots NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open scoped Classical
attribute [local instance] Classical.propDecidable

def hit (q : Query) (j : ℕ) : List Bool :=
  if MonomialScan.inc q.key (q.label j) then
    (slots q.key).map (q.label j) ++ [q.value j]
  else []

def answer (q : Query) : List Bool := (List.range q.n).flatMap (hit q)

def project (w key row : Term k) : Plan k :=
  maskedLoop w (.read (key.up.plus index)) (put (.read (row.up.plus index)))

theorem projected (w key row : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (U C n : ℕ) (left right : Fin n→Bool)
    (size : w.eval v=n) (limit : n≤U)
    (spaceL : key.eval v+n≤C) (spaceR : row.eval v+n≤C)
    (src : view m (key.eval v) n=List.ofFn left)
    (dst : view m (row.eval v) n=List.ofFn right) :
    text_ U m C (project w key row) v=(slots left).map right := by
  have hit_ (i : Fin n) :
      (Rel.read (key.up.plus index)).holds (extend v i.val) m C ↔ left i=true := by
    change (key.up.plus index).eval (extend v i.val)<C ∧
      m ((key.up.plus index).eval (extend v i.val):ℕ)=true ↔ _
    simp only [Term.plus,Term.eval,Bin.eval,Term.lifted,index_value]
    have bit := view_field m (key.eval v) n left src i
    rw [and_iff_right (by have := i.isLt;omega : key.eval v+i.val<C)]
    rw [bit]
  have emit (i : Fin n) (_ : left i=true) :
      text_ U m C (put (.read (row.up.plus index))) (extend v i.val) = [right i] := by
    have actual : (Rel.read (row.up.plus index)).holds (extend v i.val) m C ↔ right i=true := by
      change (row.up.plus index).eval (extend v i.val)<C ∧
        m ((row.up.plus index).eval (extend v i.val):ℕ)=true ↔ _
      simp only [Term.plus,Term.eval,Bin.eval,Term.lifted,index_value]
      have bit := view_field m (row.eval v) n right dst i
      rw [and_iff_right (by have := i.isLt;omega : row.eval v+i.val<C)]
      rw [bit]
    rw [one_]
    exact congrArg (fun b=>[b]) (determined (right i) _ actual)
  rw [project,masked_ _ _ _ _ _ _ _ size limit left (fun i=>[right i]) hit_ emit,
    ← List.map_eq_flatMap]

def field (key bank : Span k) (j : Term k) : Plan k :=
  let a := NativeDfsControl.Archive.position bank.start (stride key) j
  .guard_ (MonomialScan.includes key.size key.start a)
    (.seq (project key.size key.start a) (put (.read (a.plus key.size))))

def count (key bank : Span k) : Plan k :=
  let exact_ : Rel (k+1) := .pure_ (.eq ((stride key).up.times index) bank.size.up)
  select_ exact_ (times index (field key.up.up bank.up.up index))theorem one (q:Query) (key bank:Span k) (j:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (U C:ℕ)
    (left:Has key v m C (List.ofFn q.key)) (data:Has bank v m C q.bank) (inside:j.eval v<q.n) (cap : q.width≤U):
    text_ U m C (field key bank j) v=hit q (j.eval v):=by
  let i:=j.eval v;let a:=NativeDfsControl.Archive.position bank.start (stride key) j
  have w:key.size.eval v=q.width:=left.length_.trans List.length_ofFn
  have at_:a.eval v=bank.start.eval v+(q.width+1)*i:=by rw [show a=NativeDfsControl.Archive.position bank.start (stride key) j from rfl,NativeDfsControl.Archive.position,Term.plus,Term.eval,Bin.eval,Term.times_value];change _+(key.size.eval v+1)*i=_;rw [w]
  have row:=blocks_field (q.width+1) q.n (bank.start.eval v) i q.row (row_size q) m inside data.view_
  have source_:view m (a.eval v) (q.row i).length=q.row i:=by rw [row_size,at_];exact row
  obtain ⟨tag,last⟩:=view_split m (a.eval v) (List.ofFn (q.label i)) [q.value i] source_
  rw [List.length_ofFn] at tag last
  have end_:bank.start.eval v+q.n*(q.width+1)≤C:=by simpa only [bank_size] using data.room
  have fits:(q.width+1)*(i+1)≤(q.width+1)*q.n:=Nat.mul_le_mul_left _ inside
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (q.width+1) q.n] at fits
  have addr:a.eval v+q.width<C:=by omega
  have match_: (MonomialScan.includes key.size key.start a).holds v m C ↔ MonomialScan.inc q.key (q.label i):=
    MonomialScan.includes_ _ _ _ _ _ _ _ _ _ w (by simpa only [List.length_ofFn] using left.room) (by omega)
      (by simpa only [List.length_ofFn] using left.view_) tag
  have b:m (a.eval v+q.width:ℕ)=q.value i:=List.cons.inj last|>.1
  have read_:(Rel.read (a.plus key.size)).holds v m C↔q.value i=true:=by
    change (a.eval v+key.size.eval v<C ∧ m (a.eval v+key.size.eval v:ℕ)=true)↔_
    rw [w,and_iff_right addr,b]
  change (if (MonomialScan.includes key.size key.start a).holds v m C then text_ U m C (.seq (project key.size key.start a) (put (.read (a.plus key.size)))) v else [])=hit q i
  by_cases h:MonomialScan.inc q.key (q.label i)
  · rw [if_pos (match_.mpr h),text_,one_,hit,if_pos h]
    rw [projected key.size key.start a v m U C q.width q.key (q.label i) w cap
      (by simpa only [List.length_ofFn] using left.room) (by omega)
      (by simpa only [List.length_ofFn] using left.view_) tag]
    exact congrArg (fun z => (slots q.key).map (q.label i) ++ [z])
      (determined (q.value i) _ read_)
  · rw [if_neg (fun p=>h (match_.mp p)),hit,if_neg h]

theorem scanned (q:Query) (key bank:Span k) (v:Fin k→ℕ) (m:ℤ→Bool) (U C:ℕ)
    (left:Has key v m C (List.ofFn q.key)) (data:Has bank v m C q.bank) (small:q.n<U) (capacity : q.width≤U):
    text_ U m C (count key bank) v=answer q:=by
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
  simpa only [idx] using one q key.up.up bank.up.up index _ m U C first second (by rw [idx];exact List.mem_range.mp hi) capacity

theorem lookup:Prints Query.file answer:=by
  apply primitive _ _ (tagged source (count (first source) (second source)));intro q
  let x:=q.file;let n:=x.length
  have parts:=pair_within (original x) (n+1) (n+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) (count (first source) (second source))
  have nbank:q.n≤q.bank.length:=by rw [bank_size];exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
  apply parts.1.trans
  exact scanned q _ _ _ _ _ _ (parts.2.1.raise (Nat.le_succ _))
    (parts.2.2.raise (Nat.le_succ _)) (by have r:=parts.2.2.room;omega)
    (by have l:=parts.2.1.room;rw [List.length_ofFn] at l;omega)
#print axioms projected
#print axioms one
#print axioms lookup
end SharpETH.Compact.MonomialRestriction

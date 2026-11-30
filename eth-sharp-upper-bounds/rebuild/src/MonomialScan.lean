import LocalTrackedLookup
import Paper7.NativeDfsArchiveLookup

/-! A physical monomial bank is an ordinary fixed-stride binary archive.
The key is the current selected support. A row matches iff its monomial
support is a subset; this is tested on actual tape bits, not by a prepared
substitution oracle. Each row has a genuine delimiter/payload bit, so
even an empty support contributes one record. -/
noncomputable section
namespace SharpETH.Compact.MonomialScan
open Paper7
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Parts NativeDfsControl.Archive
open NativeDfsNetwork.Directory.Creation.Assemble NativeDfsLeaf
open NativeMoment NativeBinary NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation
open scoped Classical
attribute [local instance] Classical.propDecidable

def inc {w : ℕ} (x y : Fin w → Bool) : Prop :=
  ∀ i, y i = true → x i = true

def includes (n a b : Term k) : Rel k :=
  .not (.ex n (.and (.read (b.up.plus index)) (.not (.read (a.up.plus index)))))

theorem includes_ (n a b : Term k) (v : Fin k → ℕ) (m : ℤ → Bool) (C w : ℕ)
    (x y : Fin w→Bool) (s : n.eval v=w) (l:a.eval v+w≤C) (r:b.eval v+w≤C)
    (lhs:view m (a.eval v) w=List.ofFn x) (rhs:view m (b.eval v) w=List.ofFn y) :
    (includes n a b).holds v m C ↔ inc x y := by
  have left:=view_field m (a.eval v) w x lhs
  have right:=view_field m (b.eval v) w y rhs
  have bad (j:ℕ) (hj:j<w) :
      (Rel.and (.read (b.up.plus index)) (.not (.read (a.up.plus index)))).holds
        (extend v j) m C ↔ y ⟨j,hj⟩=true ∧ x ⟨j,hj⟩≠true := by
    change (((b.up.plus index).eval _<C ∧ m ((b.up.plus index).eval _)=true) ∧
      ¬((a.up.plus index).eval _<C ∧ m ((a.up.plus index).eval _)=true)) ↔ _
    simp only [Term.plus,Term.eval,Bin.eval,Term.lifted,index_value]
    have ax:=left ⟨j,hj⟩
    have bx:=right ⟨j,hj⟩
    change m (a.eval v+j:ℕ)=x ⟨j,hj⟩ at ax
    change m (b.eval v+j:ℕ)=y ⟨j,hj⟩ at bx
    rw [and_iff_right (by omega:a.eval v+j<C),and_iff_right (by omega:b.eval v+j<C),ax,bx]
  change (¬∃j<n.eval v,_) ↔ _
  rw [s]
  constructor
  · intro h j hy
    by_contra fail
    exact h ⟨j.val,j.isLt,(bad j.val j.isLt).mpr ⟨hy,fail⟩⟩
  · intro h ha
    obtain ⟨j,hj,fail⟩:=ha
    have fails := (bad j hj).mp fail
    exact fails.2 (h ⟨j,hj⟩ fails.1)

def hit (q : NativeDfsControl.Archive.Query) (j : ℕ) : List Bool :=
  if inc q.key (q.label j) then [q.value j] else []

def answer (q : NativeDfsControl.Archive.Query) : List Bool :=
  (List.range q.n).flatMap (hit q)

def field (key bank : Span k) (j : Term k) : Plan k :=
  let a := NativeDfsControl.Archive.position bank.start (stride key) j
  .guard_ (includes key.size key.start a) (put (.read (a.plus key.size)))

def count (key bank : Span k) : Plan k :=
  let exact_ : Rel (k+1) := .pure_ (.eq ((stride key).up.times index) bank.size.up)
  select_ exact_ (times index (field key.up.up bank.up.up index))
theorem one (q:Query) (key bank:Span k) (j:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (U C:ℕ)
    (left:Has key v m C (List.ofFn q.key)) (data:Has bank v m C q.bank) (inside:j.eval v<q.n):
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
  have match_: (includes key.size key.start a).holds v m C ↔ inc q.key (q.label i):=
    includes_ _ _ _ _ _ _ _ _ _ w (by simpa only [List.length_ofFn] using left.room) (by omega)
      (by simpa only [List.length_ofFn] using left.view_) tag
  have b:m (a.eval v+q.width:ℕ)=q.value i:=List.cons.inj last|>.1
  have read_:(Rel.read (a.plus key.size)).holds v m C↔q.value i=true:=by
    change (a.eval v+key.size.eval v<C ∧ m (a.eval v+key.size.eval v:ℕ)=true)↔_
    rw [w,and_iff_right addr,b]
  change (if (includes key.size key.start a).holds v m C then text_ U m C (put (.read (a.plus key.size))) v else [])=hit q i
  by_cases h:inc q.key (q.label i)
  · rw [if_pos (match_.mpr h),one_,hit,if_pos h]
    exact congrArg (fun z=>[z]) (determined (q.value i) _ read_)
  · rw [if_neg (fun p=>h (match_.mp p)),hit,if_neg h]

theorem scanned (q:Query) (key bank:Span k) (v:Fin k→ℕ) (m:ℤ→Bool) (U C:ℕ)
    (left:Has key v m C (List.ofFn q.key)) (data:Has bank v m C q.bank) (small:q.n<U):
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
  simpa only [idx] using one q key.up.up bank.up.up index _ m U C first second (by rw [idx];exact List.mem_range.mp hi)

theorem lookup:Prints Query.file answer:=by
  apply primitive _ _ (tagged source (count (first source) (second source)));intro q
  let x:=q.file;let n:=x.length
  have parts:=pair_within (original x) (n+1) (n+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) (count (first source) (second source))
  have nbank:q.n≤q.bank.length:=by rw [bank_size];exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
  apply parts.1.trans;exact scanned q _ _ _ _ _ _ (parts.2.1.raise (Nat.le_succ _)) (parts.2.2.raise (Nat.le_succ _)) (by have r:=parts.2.2.room;omega)
open MainDifferences CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def query {w : ℕ} (terms : List (Finset (Fin w))) (A : Finset (Fin w)) : Query :=
  ⟨w,terms.length,(fun i => decide (i∈A)),
    (fun j i => decide (i∈terms[j]?.getD ∅)),(fun _ => true)⟩

theorem source_extent {w : ℕ} (terms : List (Finset (Fin w))) (A : Finset (Fin w)) :
    (query terms A).file.length=2*w+terms.length*(w+1)+1 := by
  rw [Query.file,Product.pair_size,List.length_ofFn,bank_size]
  simp only [query]

theorem source_contains_terms {w : ℕ} (terms : List (Finset (Fin w))) (A : Finset (Fin w)) :
    terms.length ≤ (query terms A).file.length := by
  have h : terms.length ≤ terms.length*(w+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [source_extent]
  omega

theorem bank_independent_support {w : ℕ} (terms : List (Finset (Fin w))) (A B : Finset (Fin w)) :
    (query terms A).bank = (query terms B).bank := rfl

private theorem mask_sub {w : ℕ} (T A : Finset (Fin w)) :
    inc (fun i => decide (i ∈ A)) (fun i => decide (i ∈ T)) ↔ T ⊆ A := by
  simp only [inc,decide_eq_true_eq]
  rfl

private theorem selection_tally {w : ℕ} (terms : List (Finset (Fin w))) (A : Finset (Fin w)) :
    terms.flatMap (fun T => if T ⊆ A then [true] else []) =
      tally (monomialCount terms A) := by
  induction terms with
  | nil => rfl
  | cons T ts ih =>
    by_cases fit : T ⊆ A
    · simp [fit,monomialCount,tally,List.replicate_succ] at ih ⊢
      exact ih
    · simpa [fit,monomialCount,tally] using ih

theorem exact_count {w : ℕ} (terms : List (Finset (Fin w))) (A : Finset (Fin w)) :
    answer (query terms A) = tally (monomialCount terms A) := by
  have rows : (List.range terms.length).map (fun j => terms[j]?.getD ∅) = terms := by
    apply List.ext_getElem
    · simp
    · intro i _ hi
      simp [List.getElem?_eq_getElem hi]
  rw [← selection_tally]
  conv_rhs => rw [← rows]
  change (List.range terms.length).flatMap (hit (query terms A)) =
    ((List.range terms.length).map (fun j => terms[j]?.getD ∅)).flatMap
      (fun T => if T ⊆ A then [true] else [])
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  change (if inc (fun i => decide (i∈A)) (fun i => decide (i∈terms[j]?.getD ∅))
    then [true] else []) = _
  simp only [mask_sub]

/-- One fixed ordinary machine measures monomial counts from the actual
bits on tape. Polynomial time and visited interval apply to the same run. -/
theorem literal_count_machine :
    ∃ D : Decider, ∃ o : Fin D.k, ∃ C e : ℕ,
      ∀ (w : ℕ) (terms : List (Finset (Fin w))) (A : Finset (Fin w)),
        let src := (query terms A).file
        ∃ t ≤ C*(src.length+1)^e,
          FileCall.Returns D o (Fields.word src) (Fields.word (tally (monomialCount terms A))) t t := by
  obtain ⟨D,o,C,e,h⟩ := lookup.returns
  refine ⟨D,o,C,e,?_⟩
  intro w terms A
  simpa only [exact_count] using h (query terms A)

#print axioms includes_
#print axioms one
#print axioms scanned
#print axioms lookup
#print axioms source_extent
#print axioms source_contains_terms
#print axioms bank_independent_support
#print axioms exact_count
#print axioms literal_count_machine

end SharpETH.Compact.MonomialScan

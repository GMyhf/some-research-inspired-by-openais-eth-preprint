import Paper7.NativeDfsFileArguments
import Paper7.NativeDfsFileOperations

/-! From the actual little-endian word, print the number of initial
zero bits. All-zero and empty files return their true lengths. The
machine chooses the first one by a bounded scan of its actual tape. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile.FirstBit
open NativeDfsControl NativeDfsControl.Files NativeBinary NativePhysicalSlots.Stream
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open scoped Classical
def index_:List Bool→ℕ
  | []=>0
  | true::_=>0
  | false::xs=>index_ xs+1
theorem record (xs:Files.Word):
    index_ xs≤xs.length ∧ (∀j < index_ xs,xs[j]?=some false) ∧
      (index_ xs<xs.length→xs[index_ xs]?=some true):=by
  induction xs with
  | nil=>exact ⟨Nat.le_refl 0,fun _ h=>False.elim (Nat.not_lt_zero _ h),fun h=>False.elim (Nat.not_lt_zero _ h)⟩
  | cons c cs ih=>
    cases c
    · change index_ cs+1≤cs.length+1 ∧ _ ∧ _
      refine ⟨Nat.succ_le_succ ih.1,?_,?_⟩
      · intro j lt_;cases j with
        | zero=>rfl
        | succ j=>exact ih.2.1 j (Nat.lt_of_succ_lt_succ lt_)
      · intro room;exact ih.2.2 (Nat.lt_of_succ_lt_succ room)
    · exact ⟨Nat.zero_le _,fun _ h=>False.elim (Nat.not_lt_zero _ h),fun _=>rfl⟩
def candidate:Rel 2:=.and (.not (.ex index (.read index)))
  (.or (.pure_ (.eq index ((Term.var 0:Term 1).up))) (.read index))
theorem target (xs:Files.Word) (j:ℕ) (inside:j<xs.length+1):
    candidate.holds (extend (fun _:Fin 1=>xs.length) j) (memory xs) (xs.length+1) ↔ j=index_ xs:=by
  let m:=memory xs;let k:=index_ xs
  have spec:=record xs
  have val (i:ℕ) (hi:i<xs.length):(some (m (i:ℕ)))=xs[i]?:=by rw [List.getElem?_eq_getElem hi];exact congrArg some (memory_at xs ⟨i,hi⟩)
  have before (i:ℕ) (hi:i<k):m (i:ℕ)=false:=Option.some.inj ((val i (hi.trans_le spec.1)).trans (spec.2.1 i hi))
  have hit (hk:k<xs.length):m (k:ℕ)=true:=Option.some.inj ((val k hk).trans (spec.2.2 hk))
  change (¬(∃i < j,i<xs.length+1 ∧ m (i:ℕ)=true)) ∧ (j=xs.length ∨ j<xs.length+1 ∧ m (j:ℕ)=true) ↔ _
  constructor
  · rintro ⟨none,stop⟩;rcases lt_trichotomy j k with early|same|late
    · have no:=before j early
      rcases stop with done_|yes
      · exact False.elim ((early.trans_le spec.1).ne done_)
      · rw [no] at yes;exact False.elim (Bool.false_ne_true yes.2)
    · exact same
    · exact False.elim (none ⟨k,late,late.trans inside,hit (by omega)⟩)
  · intro same;change j=k at same;subst j
    refine ⟨?_,?_⟩
    · rintro ⟨i,lo,_,yes⟩;rw [before i lo] at yes;contradiction
    · rcases lt_or_eq_of_le spec.1 with below|edge
      · exact Or.inr ⟨Nat.lt_succ_of_le spec.1,hit below⟩
      · exact Or.inl edge
theorem physical {α:Type} (word:α→Files.Word):Prints word (fun q=>tally (index_ (word q))):=by
  apply primitive _ _ (select_ candidate (many index true));intro q
  let xs:=word q;let n:=xs.length;let v:=fun _:Fin 1=>n
  have bound:index_ xs<n+1:=Nat.lt_succ_of_le (record xs).1
  change text_ (n+1) (memory xs) (n+1) (select_ candidate (many index true)) v=tally (index_ xs)
  rw [selected_ candidate (many index true) (n+1) (memory xs) (n+1) (index_ xs) v bound (target xs)]
  rw [many_ index true _ _ _ _ (by rw [index_value];exact bound.le),index_value];rfl
end Paper7.NativeRow.PublicFile.FirstBit
#print axioms Paper7.NativeRow.PublicFile.FirstBit.physical

import Paper7.NormalBarrierLowWeightPivotRelation
import Paper7.NativeGraphScoreCounter
import Paper7.NativeBinaryCopy
import Paper7.CircuitLanguageResidueReadback

namespace Paper7.NormalBarrier.LowWeight.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Public Interpreter Flat
open PermissionBareRecordRelation PermissionBarePrefixMachine PermissionBareVacancyLookup
open CircuitLanguages.Preparation ResidueVerdict NativeBinary
attribute [local instance] Classical.propDecidable

def temp (b n:Term k):=b.plus (NativeGraphCounter.workspace n)
def flag (b n:Term k):=(temp b n).plus n
def paint (b n d:Term k):Family k:=NativeGraphCounter.fill n (temp b n) (temp b n) (dst b.up n.up d.up index)
def flagger (b n d:Term k):Family k:=((Rel.not (any_ b n d)).compile (temp b n)).source (flag b n)
def advance (b n d:Term k):Family k:=
  .seq (grid b n) (.seq (paint b n d) (.seq (flagger b n d) (copyTemplate n (temp b n) b)))

theorem temp_at (b n:Term k) (v:Fin k→ℕ):(temp b n).eval v=PermissionBareVacancyLookup.finish (b.eval v) (n.eval v):=by
  change b.eval v+(NativeGraphCounter.workspace n).eval v=_
  rw [NativeGraphCounter.fee];unfold PermissionBareVacancyLookup.finish NativeGraphCounter.width;omega

theorem advanced (b n d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (xs:List Bool) (len:n.eval v=xs.length)
    (in_:∀i<n.eval v,m (b.eval v+i:ℕ)=bit xs i):
    let out:=rows 0 m ((advance b n d).rows v)
    agree (b.eval v) out m ∧ (∀i<n.eval v,out (b.eval v+i:ℕ)=bit (target (d.eval v) xs) i) ∧
      out ((flag b n).eval v)=!(successor (d.eval v) xs).isSome:=by
  let a:=b.eval v;let w:=n.eval v;let A:=(temp b n).eval v;let Z:=(flag b n).eval v
  let first_:=rows 0 m ((grid b n).rows v)
  let second:=rows 0 first_ ((paint b n d).rows v)
  let third:=rows 0 second ((flagger b n d).rows v)
  have az:Z=A+w:=rfl
  have ap:A=PermissionBareVacancyLookup.finish a w:=temp_at .. 
  have room:a+w≤A:=by dsimp only [PermissionBareVacancyLookup.finish] at ap;omega
  obtain ⟨old,table_⟩:=generated b n v m (bit xs) in_
  have atlas:Table a w first_ (bit xs):=⟨fun i hi=>(old (a+i) (by change a+i<a+w;omega)).trans (in_ _ hi),table_⟩
  obtain ⟨previous,result⟩:=NativeGraphCounter.filled n (temp b n) (temp b n) (dst b.up n.up d.up index) v first_ le_rfl
  have bits (i:ℕ) (hi:i<w):second (A+i:ℕ)=bit (target (d.eval v) xs) i:=by
    apply (result i hi).trans
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simpa only [Term.lifted,index_value] using digit_ b.up n.up d.up index (extend v i) first_ xs A
      (by simpa only [Term.lifted] using len) (by simpa only [Term.lifted] using atlas)
      (by simpa only [Term.lifted] using ap.ge) (by simpa only [Term.lifted,index_value] using hi)
  let f:=((Rel.not (any_ b n d)).compile (temp b n))
  have h:= (Rel.not (any_ b n d)).compiled (temp b n) v first_
  obtain ⟨last_,untouched⟩:=formula A f (flag b n) v first_ h.1 (by change A≤Z;omega) second previous
  have stop:third Z=!(successor (d.eval v) xs).isSome:=by
    apply last_.trans;apply Bool.eq_iff_iff.mpr
    rw [h.2]
    change (¬(any_ b n d).holds v first_ A) ↔ _
    rw [moves b n d v first_ xs A len atlas ap.ge,←any_move]
    simp
  have read_ (i:ℕ) (hi:i<w):third (A+i:ℕ)=bit (target (d.eval v) xs) i:=
    (untouched _ (by change A+i<Z;omega)).trans (bits i hi)
  let lastMem:=rows 0 third (copyRows w A a)
  have copy:=copy_value w A a third (Or.inr room)
  have span:∀i:Fin w,lastMem (a+i.val:ℕ)=third (A+i.val:ℕ):=by
    simp only [view_ofFn,List.ofFn_inj] at copy
    exact congrFun copy
  simp only [advance,Family.rows,rows_append,copy_template]
  refine ⟨fun i hi=>?_,fun i hi=>(span ⟨i,hi⟩).trans (read_ i hi),?_⟩
  · exact (copy_other w A a i third (Or.inl hi)).trans ((untouched _ (by change i<Z;omega)).trans
      ((previous _ (by change i<A;omega)).trans (old _ (by change i<a+w;omega))))
  · exact (copy_other w A a Z third (Or.inr (by omega))).trans stop

end Paper7.NormalBarrier.LowWeight.Physical
#print axioms Paper7.NormalBarrier.LowWeight.Physical.advanced


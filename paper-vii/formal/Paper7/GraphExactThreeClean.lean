import Paper7.CNFCloningWeights
import Mathlib.Data.List.Dedup

/-! Remove tautologies and repeated literals while retaining the actual original
variables, their weights, and a subset of the old literal occurrences. -/
namespace Paper7.GraphExactThree
open DefinitionalCNF CNFCloning
variable {V : Type} [DecidableEq V]

def taut (c : Clause V) : Bool := c.any (fun l => decide ((l.1,!l.2)∈c))

def clean : CNF V→CNF V
  | [] => []
  | c::cs => if taut c then clean cs else c.dedup::clean cs

theorem taut_true (c : Clause V) (x : V→Bool) (h : taut c=true) : clauseValue x c=true := by
  obtain ⟨⟨v,b⟩,hb,neg⟩:=List.any_eq_true.mp h
  have n : (v,!b)∈c := of_decide_eq_true neg
  rw [clauseValue,List.any_eq_true]
  by_cases eq : x v=b
  · exact ⟨_,hb,by cases b <;> simp_all [literalValue]⟩
  · exact ⟨_,n,by cases b <;> cases h : x v <;> simp_all [literalValue]⟩

theorem clean_value (F : CNF V) (x : V→Bool) : Holds (clean F) x ↔ Holds F x := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : taut c
    · simp [clean,h,Holds] at ih ⊢
      exact ⟨fun hc => ⟨taut_true _ _ h,ih.mp hc⟩,fun hc => ih.mpr hc.2⟩
    · have eq : clauseValue x c.dedup=true ↔ clauseValue x c=true := by
        simp [clauseValue,List.any_eq_true]
      simp only [clean,h,Bool.false_eq_true,if_false,Holds,List.mem_cons,forall_eq_or_imp,eq] at ih ⊢
      exact and_congr_right (fun _ => ih)

theorem distinct (c : Clause V) (ht : taut c=false) : (c.dedup.map Prod.fst).Nodup := by
  apply (List.nodup_dedup c).map_on
  rintro ⟨v,a⟩ ha ⟨u,b⟩ hb eq
  dsimp only at eq;subst u
  by_contra ne
  have op : b= !a := by cases b <;> cases a <;> simp_all
  have both : taut c=true := List.any_eq_true.mpr ⟨(v,a),List.mem_dedup.mp ha,
    decide_eq_true (by simpa only [←op] using List.mem_dedup.mp hb)⟩
  rw [ht] at both
  contradiction

theorem clean_data (F : CNF V) (width : ∀c∈F,c.length≤3) :
    (clean F).length≤F.length ∧ ∀k∈clean F,k.length≤3 ∧ (k.map Prod.fst).Nodup := by
  induction F with
  | nil => simp [clean]
  | cons c cs ih =>
    obtain ⟨len,rest⟩:=ih (fun k hk => width k (List.mem_cons_of_mem _ hk))
    by_cases yes : taut c=true
    · simp only [clean,yes,if_true,List.length_cons]
      exact ⟨by omega,rest⟩
    · simp only [clean,yes,Bool.false_eq_true,if_false,List.length_cons,List.mem_cons,forall_eq_or_imp]
      exact ⟨by omega,⟨(List.dedup_sublist c).length_le.trans (width c (by simp)),distinct c (by simpa using yes)⟩,rest⟩

theorem count_sub {α : Type} (p : α→Bool) {a b : List α} (h : a.Sublist b) : a.countP p≤b.countP p := by
  induction h with
  | slnil => simp
  | cons _ _ ih => rw [List.countP_cons];omega
  | cons₂ _ _ ih => simp only [List.countP_cons];omega

theorem clean_occurs (F : CNF V) (v : V) : occurrences (clean F) v≤occurrences F v := by
  induction F with
  | nil => exact le_rfl
  | cons c cs ih =>
    change (clean (c::cs)).flatten.countP _≤(c++cs.flatten).countP _
    rw [List.countP_append]
    by_cases yes : taut c=true
    · simp only [clean,yes,if_true]
      exact ih.trans (Nat.le_add_left _ _)
    · simp only [clean,yes,Bool.false_eq_true,if_false,List.flatten_cons,List.countP_append]
      exact Nat.add_le_add (count_sub _ (List.dedup_sublist c)) ih

end Paper7.GraphExactThree
#print axioms Paper7.GraphExactThree.clean_value
#print axioms Paper7.GraphExactThree.clean_data
#print axioms Paper7.GraphExactThree.clean_occurs

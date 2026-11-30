import Paper7.AlgebraPermissionUniversalMarkedInstance
import Paper7.AlgebraPermissionUniversalAugmentedDegree

/-! Actual width and literal degrees after adding the two opposite
recognizable marker clauses on the new variable. -/
namespace Paper7.PermissionUniversalMarkerRows
open DefinitionalCNF CNFCloning PermissionUniversalMarkedCNF
variable {V:Type} [DecidableEq V] (F:CNF V)

theorem renamed_left (v:V):occurrences (rename (Sum.inl:V→V⊕Unit) F) (.inl v)=occurrences F v:=by
  induction F with
  | nil=>rfl
  | cons D R ih=>
    unfold occurrences at ih ⊢
    simp only [rename,List.map_cons,List.flatten_cons,List.countP_append,List.countP_map] at ih ⊢
    rw [ih];congr 1
    apply List.countP_congr;intro l _;simp

theorem renamed_right:occurrences (rename (Sum.inl:V→V⊕Unit) F) (.inr ())=0:=by
  induction F with
  | nil=>rfl
  | cons D R ih=>
    unfold occurrences at ih ⊢
    simp only [rename,List.map_cons,List.flatten_cons,List.countP_append,List.countP_map] at ih ⊢
    rw [ih];simp [Function.comp_def]

theorem degree (small:∀v,Fintype.card (Fiber F v)≤3) (v:V⊕Unit):Fintype.card (Fiber (marked F) v)≤3:=by
  rw [NormalBarrier.CircuitOrdinary.occurrences_card,marked,occurrences_append]
  rcases v with v|⟨⟩
  · rw [renamed_left,←NormalBarrier.CircuitOrdinary.occurrences_card]
    simpa [occurrences] using small v
  · rw [renamed_right];simp [occurrences]

omit [DecidableEq V] in
theorem three (bound:∀C∈F,C.length≤3) (C:Clause (V⊕Unit)) (h:C∈marked F):C.length≤3:=by
  rcases List.mem_append.mp h with h|h
  · rcases List.mem_map.mp h with ⟨D,hd,rfl⟩;simpa using bound _ hd
  · rcases List.mem_cons.mp h with rfl|h;exact Nat.le_of_lt (by decide:1<3)
    rcases List.mem_singleton.mp h with rfl;exact Nat.le_of_lt (by decide:1<3)

#print axioms degree
#print axioms three
end Paper7.PermissionUniversalMarkerRows

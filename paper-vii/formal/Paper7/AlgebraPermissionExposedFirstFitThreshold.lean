import Paper7.AlgebraPermissionExposedFirstFitRank
import Mathlib.Data.List.OfFn

/-! The hardware-level threshold bits for loads determine room,
the first legal column, both coincident arrivals and the exact
within-class ordinal of either source endpoint. -/
namespace Paper7.PermissionExposedFirstFit
variable {q:ℕ}

theorem room_bit (R:ℕ) (hi:2≤R) (A:Table q) (e:Pair q) (c:Fin q):fits R A e c ↔
    ¬∃r:Fin q,(r=e.1 ∨ r=e.2) ∧ R-2<A r c:=by
  constructor
  · rintro ⟨h1,h2⟩ ⟨r,(rfl|rfl),bad⟩ <;> omega
  · intro h
    have a:¬R-2<A e.1 c:=fun bad=>h ⟨e.1,.inl rfl,bad⟩
    have b:¬R-2<A e.2 c:=fun bad=>h ⟨e.2,.inr rfl,bad⟩
    exact ⟨by omega,by omega⟩

theorem first_bit [NeZero q] (R:ℕ) (A:Table q) (e:Pair q) (c:Fin q) (exists_:∃s,fits R A e s):
    c=first R A e ↔ fits R A e c ∧ ¬∃s:Fin q,s<c ∧ fits R A e s:=by
  let test:=fun j:Fin q=>decide (fits R A e j)
  have spec:(List.finRange q).find? test=some c ↔ fits R A e c ∧ ¬∃s:Fin q,s<c ∧ fits R A e s:=by
    change (List.ofFn id).find? test=some (id c) ↔ _
    rw [List.find?_ofFn_eq_some_of_injective Function.injective_id]
    simp [test]
  rw [←spec]
  unfold first
  change c=((List.finRange q).find? test).getD 0 ↔ _
  cases eq:(List.finRange q).find? test with
  | none=>
    obtain ⟨s,hs⟩:=exists_
    have no:=List.find?_eq_none.mp eq s (List.mem_finRange s)
    simp [test,hs] at no
  | some j=>simp [eq_comm]

theorem update_bit (A:Table q) (e:Pair q) (c r j:Fin q) (t:ℕ):
    t<put A e c r j ↔ t<A r j ∨
      (j=c ∧ (((r=e.1 ∨ r=e.2) ∧ (t=0 ∨ t-1<A r j)) ∨
        (r=e.1 ∧ r=e.2 ∧ (t<2 ∨ t-2<A r j)))):=by
  by_cases col:j=c <;> by_cases one:r=e.1 <;> by_cases two:r=e.2 <;>
    simp_all [put,charge] <;> omega

theorem ordinal_bit [NeZero q] (R:ℕ) (es:ℕ→Pair q) (n:ℕ) (b:Bool) (t:ℕ):
    let l:=state R es n (owner (es n) b) (color R es n)
    t=ordinal R es n b ↔
      if b ∧ (es n).1=(es n).2 then 0<t ∧ ¬t-1<l ∧ (t=1 ∨ t-2<l)
      else ¬t<l ∧ (t=0 ∨ t-1<l):=by
  dsimp only;unfold ordinal offset
  split <;> omega

#print axioms first_bit
#print axioms update_bit
#print axioms ordinal_bit
end Paper7.PermissionExposedFirstFit

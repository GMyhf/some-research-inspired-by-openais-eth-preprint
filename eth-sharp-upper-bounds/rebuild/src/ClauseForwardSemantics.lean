import ClauseWholeModel

namespace SharpETH.GeneralSender.ClauseBank

def supportCount {n : Nat} (A : Finset (Fin n)) (L : List (Finset (Fin n))) : Nat :=
  L.countP (fun S=>decide (S ⊆ A))

def gate {n : Nat} (A : Finset (Fin n)) (c : {x : Nat // x/2<n}) : Bool :=
  decide (⟨c.val/2,c.property⟩ ∈ A) != decide (c.val%2=1)

theorem count_term {n : Nat} (A : Finset (Fin n)) (c : {x : Nat // x/2<n})
    (S : Finset (Fin n)) :
    supportCount A (codedTerms n c.val c.property S) =
      if S ⊆ A then
        (if c.val%2=1 then 1 else 0) + (if (⟨c.val/2,c.property⟩ : Fin n) ∈ A then 1 else 0)
      else 0 := by
  let v : Fin n := ⟨c.val/2,c.property⟩
  change supportCount A (if decide (c.val%2=1) then [S,S∪{v}] else [S∪{v}]) = _
  by_cases h:S⊆A <;> by_cases hv:v∈A <;> by_cases hem:c.val%2=1
  all_goals simp [supportCount,Finset.insert_subset_iff,h,hv,hem,v] at *

theorem count_flatmap {n : Nat} (A : Finset (Fin n)) (c : {x : Nat // x/2<n})
    (L : List (Finset (Fin n))) :
    supportCount A (L.flatMap (codedTerms n c.val c.property)) =
    supportCount A L *
      ((if c.val%2=1 then 1 else 0) + (if (⟨c.val/2,c.property⟩ : Fin n) ∈ A then 1 else 0)) := by
  induction L with
  | nil => simp [supportCount]
  | cons S L ih =>
    rw [List.flatMap_cons]
    have ad (U V : List (Finset (Fin n))) : supportCount A (U++V)=supportCount A U+supportCount A V := by
      simp [supportCount]
    rw [ad,count_term A c S,ih]
    by_cases h:S⊆A <;> simp [supportCount,h,Nat.add_mul,Nat.add_comm]

theorem count_gate {n : Nat} (A : Finset (Fin n)) (c : {x : Nat // x/2<n})
    (L : List (Finset (Fin n))) :
    supportCount A (L.flatMap (codedTerms n c.val c.property)) % 2 =
      (supportCount A L % 2) * (gate A c).toNat := by
  rw [count_flatmap]
  let v : Fin n := ⟨c.val/2,c.property⟩
  by_cases h:v∈A <;> by_cases b:c.val%2=1
  all_goals simp [gate,h,b,v]

theorem fold_semantics {n : Nat} (A : Finset (Fin n))
    (C : List {x : Nat // x/2<n}) (L : List (Finset (Fin n))) :
    supportCount A (C.foldl (fun ts c=>ts.flatMap (codedTerms n c.val c.property)) L) % 2 =
      supportCount A L % 2 * (C.all (gate A)).toNat := by
  induction C generalizing L with
  | nil => simp
  | cons c C ih =>
    rw [List.foldl_cons,ih,count_gate]
    cases h: gate A c <;> cases z: C.all (gate A) <;> simp [h,z]

theorem forward_semantics (s : BoundedClause) (A : Finset (Fin s.n)) :
    supportCount A s.stateTerms % 2 = (s.codes.all (gate A)).toNat := by
  change supportCount A
    (s.codes.foldl (fun ts c=>ts.flatMap (codedTerms s.n c.val c.property)) [∅]) % 2 = _
  rw [fold_semantics]
  simp [supportCount]

#print axioms count_flatmap
#print axioms count_gate
#print axioms forward_semantics
end SharpETH.GeneralSender.ClauseBank

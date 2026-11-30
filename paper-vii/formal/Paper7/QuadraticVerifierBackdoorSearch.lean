import Paper7.QuadraticVerifierBackdoor

/-! The first-solution depth-first algorithm, including its actual
number of visited recursion nodes. Only still-uncovered triples are
passed to a recursive call. Forbidden coordinates are skipped. -/

namespace Paper7.QuadraticVerifier.Backdoor
open Finset
open scoped BigOperators
variable {V:Type} [LinearOrder V]

structure Report (V:Type) where
  answer : Option (Finset V)
  visits : ℕ

def first (f:V→Report V) : List V→Report V
  | [] => ⟨none,0⟩
  | a::rest =>
      let r:=f a
      match r.answer with
      | some B => ⟨some (insert a B),r.visits⟩
      | none => let tail:=first f rest; ⟨tail.answer,r.visits+tail.visits⟩

theorem first_answer (f:V→Report V) (L:List V) :
    (first f L).answer=L.findSome? (fun a=>(f a).answer.map (insert a)) := by
  induction L with
  | nil => rfl
  | cons a L ih => cases e:(f a).answer <;> simp [first,e,ih]

theorem first_visits (f:V→Report V) (L:List V) (M:ℕ) (h:∀a∈L,(f a).visits≤M) :
    (first f L).visits≤L.length*M := by
  induction L with
  | nil => simp [first]
  | cons a L ih =>
    have hd:=h a (List.mem_cons_self ..)
    have ht:=ih (fun a ha=>h a (List.mem_cons_of_mem _ ha))
    cases e:(f a).answer <;> simp only [first,e,List.length_cons,Nat.add_mul,Nat.one_mul] <;> omega

def residual (a:V) (H:List (Finset V)) := H.filter fun e=>a∉e

def search (allowed:Finset V) : ℕ→List (Finset V)→Report V
  | _,[] => ⟨some ∅,1⟩
  | 0,_::_ => ⟨none,1⟩
  | b+1,e::H =>
    let r:=first (fun a=>search allowed b (residual a H)) ((e∩allowed).sort (·≤·))
    ⟨r.answer,1+r.visits⟩

def valid (H:List (Finset V)) (B:Finset V) := ∀e∈H,∃a∈e,a∈B

def feasible (allowed:Finset V) (b:ℕ) (H:List (Finset V)) (B:Finset V) :=
  B⊆allowed ∧ B.card≤b ∧ valid H B

theorem extend {allowed B e:Finset V} {a:V} {b:ℕ} {H:List (Finset V)}
    (ea:a∈e) (permitted:a∈allowed) (h:feasible allowed b (residual a H) B) :
    feasible allowed (b+1) (e::H) (insert a B) := by
  refine ⟨insert_subset permitted h.1,(card_insert_le ..).trans (Nat.add_le_add_right h.2.1 1),?_⟩
  intro T mem
  rcases List.mem_cons.mp mem with rfl|ht
  · exact ⟨a,ea,mem_insert_self ..⟩
  · by_cases ha:a∈T
    · exact ⟨a,ha,mem_insert_self ..⟩
    · obtain ⟨i,hi,hB⟩:=h.2.2 T (by simp [residual,ht,ha])
      exact ⟨i,hi,mem_insert_of_mem hB⟩

theorem shrink {allowed B e:Finset V} {b:ℕ} {H:List (Finset V)}
    (h:feasible allowed (b+1) (e::H) B) :
    ∃a∈e∩allowed,feasible allowed b (residual a H) (B.erase a) := by
  obtain ⟨a,ea,hB⟩:=h.2.2 e (List.mem_cons_self ..)
  refine ⟨a,mem_inter.mpr ⟨ea,h.1 hB⟩,(erase_subset _ _).trans h.1,?_,?_⟩
  · have small:=card_erase_lt_of_mem hB; have orig:=h.2.1; omega
  · intro T hT
    obtain ⟨ht,away⟩:=List.mem_filter.mp hT
    obtain ⟨i,hi,hB⟩:=h.2.2 T (List.mem_cons_of_mem _ ht)
    have ne:i≠a:=fun eq=>by subst i; simp [hi] at away
    exact ⟨i,hi,mem_erase.mpr ⟨ne,hB⟩⟩

theorem sound (allowed:Finset V) (b:ℕ) (H:List (Finset V)) (B:Finset V) :
    (search allowed b H).answer=some B→feasible allowed b H B := by
  induction b generalizing H B with
  | zero =>
    cases H with
    | nil => intro h; change some ∅=some B at h; cases h; simp [feasible,valid]
    | cons => simp [search]
  | succ b ih =>
    cases H with
    | nil => intro h; change some ∅=some B at h; cases h; simp [feasible,valid]
    | cons e H =>
      simp only [search,first_answer]
      intro result
      obtain ⟨a,mem,out⟩:=List.exists_of_findSome?_eq_some result
      obtain ⟨small,found,rfl⟩:=Option.map_eq_some_iff.mp out
      obtain ⟨ea,perm⟩:=mem_inter.mp ((Finset.mem_sort _).mp mem)
      exact extend ea perm (ih _ _ found)

theorem succeeds (allowed:Finset V) (b:ℕ) (H:List (Finset V)) :
    (search allowed b H).answer.isSome ↔ ∃B,feasible allowed b H B := by
  constructor
  · intro yes
    obtain ⟨B,h⟩:=Option.isSome_iff_exists.mp yes
    exact ⟨B,sound allowed b H B h⟩
  · intro witness
    induction b generalizing H with
    | zero =>
      rcases H with _|⟨e,H⟩
      · rfl
      · obtain ⟨B,_,size,ok⟩:=witness
        obtain rfl:B=∅:=card_eq_zero.mp (by omega)
        obtain ⟨a,_,h⟩:=ok e (List.mem_cons_self ..); simp at h
    | succ b ih =>
      rcases H with _|⟨e,H⟩
      · rfl
      · obtain ⟨B,good⟩:=witness
        obtain ⟨a,ea,good'⟩:=shrink good
        simp only [search,first_answer,List.findSome?_isSome_iff,Option.isSome_map]
        exact ⟨a,(Finset.mem_sort _).mpr ea,ih _ ⟨_,good'⟩⟩

def treeBudget : ℕ→ℕ
  | 0=>1
  | b+1=>1+3*treeBudget b

theorem work (allowed:Finset V) (b:ℕ) (H:List (Finset V)) (small:∀e∈H,e.card≤3) :
    (search allowed b H).visits≤treeBudget b := by
  induction b generalizing H with
  | zero => cases H <;> rfl
  | succ b ih =>
    cases H with
    | nil => simp [search,treeBudget]
    | cons e H =>
      have fan:((e∩allowed).sort (·≤·)).length≤3:= by simpa using (card_le_card inter_subset_left).trans (small e (List.mem_cons_self ..))
      have bound:=first_visits (fun a=>search allowed b (residual a H)) ((e∩allowed).sort (·≤·)) (treeBudget b)
        (fun a _=>ih _ (fun T ht=>small T (List.mem_cons_of_mem _ (List.mem_filter.mp ht).1)))
      exact Nat.add_le_add_left (bound.trans (Nat.mul_le_mul_right _ fan)) 1

end Paper7.QuadraticVerifier.Backdoor

#print axioms Paper7.QuadraticVerifier.Backdoor.sound
#print axioms Paper7.QuadraticVerifier.Backdoor.succeeds
#print axioms Paper7.QuadraticVerifier.Backdoor.work

import Paper7.QuadraticVerifierRankTapeRun
import Mathlib.Data.List.FinRange

namespace Paper7.QuadraticVerifier.RankReduction.Physical

def flat (a : Col n):=a.1.val*n+a.2.val

theorem sorted (n : ℕ):(columns n).Pairwise (fun a b=>flat a<flat b):=by
  rw [columns,List.pairwise_flatMap];constructor
  · intro i _;rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange n).imp (fun {x y} h=>Nat.add_lt_add_left (show x.val<y.val from h) _)
  · apply (List.pairwise_lt_finRange n).imp
    intro i j h x hx y hy
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp hx;obtain ⟨b,_,rfl⟩:=List.mem_map.mp hy
    have bound:=Nat.mul_le_mul_right n (Nat.succ_le_of_lt (show i.val<j.val from h))
    rw [Nat.succ_mul] at bound
    unfold flat;dsimp only;have room:=a.isLt;omega

theorem first_min {α : Type} (as_ : List α) (rank : α→ℕ) (pred_ : α→Bool)
    (ord:as_.Pairwise (fun a b=>rank a<rank b)) (t : α):
    as_.find? pred_=some t ↔ t∈as_ ∧ pred_ t=true ∧ ∀a∈as_,rank a<rank t→pred_ a=false:=by
  induction as_ with
  | nil=>simp
  | cons x xs ih=>
    obtain ⟨small,tail⟩:=List.pairwise_cons.mp ord
    rw [List.find?_cons];by_cases yes:pred_ x=true
    · simp only [yes,Option.some.injEq]
      constructor
      · rintro rfl;refine ⟨List.mem_cons_self ..,yes,?_⟩
        intro a ha low;rcases List.mem_cons.mp ha with rfl|ha
        · omega
        · have:=small a ha;omega
      · rintro ⟨mem,_,first⟩
        rcases List.mem_cons.mp mem with eq|inside
        · exact eq.symm
        · have fail:=first x (List.mem_cons_self ..) (small _ inside);simp [yes] at fail
    · have no:pred_ x=false:=Bool.eq_false_iff.mpr yes
      simp only [no,ih tail]
      constructor
      · rintro ⟨mem,hit,all_⟩;refine ⟨List.mem_cons_of_mem _ mem,hit,?_⟩
        intro a ha low;rcases List.mem_cons.mp ha with rfl|ha
        · exact no
        · exact all_ _ ha low
      · rintro ⟨mem,hit,all_⟩
        rcases List.mem_cons.mp mem with rfl|inside
        · simp [no] at hit
        · exact ⟨inside,hit,fun a ha low=>all_ a (List.mem_cons_of_mem _ ha) low⟩

theorem pivot_iff (q : Poly n) (c : Col n):crossPivot q=some c ↔ mixed q c≠0 ∧ ∀j : Col n,flat j<flat c→mixed q j=0:=by
  rw [crossPivot,seek_find,first_min _ flat _ (sorted n)]
  simp [column_mem]

def xorNeeded (p q : Poly n):Bool:=match crossPivot p with
  | none=>false
  | some c=>Tape.bit (mixed q c)
def clear (p q : Poly n):Poly n:=if xorNeeded p q then plus q p else q

theorem clear_none (p q : Poly n) (h:crossPivot p=none):clear p q=q:=by simp [clear,xorNeeded,h]
theorem clear_some (p q : Poly n) (h:crossPivot p=some c):clear p q=clearColumn c p q:=by
  rcases field_zero_or_one (mixed q c) with hz|hz <;>simp [clear,clearColumn,xorNeeded,h,Tape.bit,hz]

theorem xor_iff (p q : Poly n):xorNeeded p q=true ↔ ∃c : Col n,crossPivot p=some c ∧ mixed q c≠0:=by
  unfold xorNeeded;cases h:crossPivot p with
  | none=>simp
  | some c=>rcases field_zero_or_one (mixed q c) with hq|hq <;>simp [Tape.bit,hq]

theorem cleared_bit (p q : Poly n) (j : ℕ):Tape.atCell (clear p q) j=
    Bool.xor (Tape.atCell q j) (xorNeeded p q && Tape.atCell p j):=by
  unfold clear;cases h:xorNeeded p q <;>simp [Tape.at_plus]

end Paper7.QuadraticVerifier.RankReduction.Physical
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.pivot_iff
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.cleared_bit


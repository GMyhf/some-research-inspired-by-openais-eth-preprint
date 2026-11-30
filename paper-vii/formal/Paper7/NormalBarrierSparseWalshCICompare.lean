import Paper7.NormalBarrierSparseWalshCIThreshold

/-! The observable signed sketch ranks a finite list of candidates.
Every candidate on at most three times the target number of
coefficients satisfies the requisite comparison with the true error. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Decoding
open Finset Condenser
open scoped BigOperators Classical
variable {I D B : Type*} [Fintype I] [Fintype D] [Fintype B]

def minimum {J : Type*} (v : J→ℤ) (z : J) : List J→J
  | []=>z
  | i::rest=>let b:=minimum v z rest; if v i≤v b then i else b

theorem min_spec {J : Type*} (v : J→ℤ) (z : J) (xs : List J) :
    v (minimum v z xs)≤v z ∧ ∀i∈xs,v (minimum v z xs)≤v i := by
  induction xs with
  | nil=>simp [minimum]
  | cons i rest ih=>
    simp only [minimum];split
    · rename_i c
      exact ⟨c.trans ih.1,fun j h=>by rcases List.mem_cons.mp h with rfl|m;exact le_rfl;exact c.trans (ih.2 j m)⟩
    · rename_i c
      exact ⟨ih.1,fun j h=>by rcases List.mem_cons.mp h with rfl|m;exact (lt_of_not_ge c).le;exact ih.2 j m⟩

theorem compare (h : D→I→B) (k loss : ℕ) (ld : 4*loss≤Fintype.card D)
    (expands : ∀S:Finset I,S.card≤4*k →
      (Fintype.card D-loss)*S.card≤(visited h S).card)
    (x z : I→ℤ) (zc : (support z).card≤3*k) (U : Finset I) (uc : U.card≤k) :
    (Fintype.card D:ℤ)*dist x z≤
      2*l1 (sketch h (fun i=>x i-z i))+4*(Fintype.card D:ℤ)*part Uᶜ x := by
  let S:=U∪support z
  let r:=fun i=>x i-z i
  let d:ℤ:=Fintype.card D
  let l:ℤ:=loss
  have cap : S.card≤4*k:=(card_union_le _ _).trans (by omega)
  have small : part Sᶜ r≤part Uᶜ x:=by
    rw [outside x z S subset_union_right]
    exact part_mono (compl_subset_compl.mpr subset_union_left) x
  have split_ := partition r S
  have low:=lower h (4*k) (Fintype.card D-loss) expands S cap r
  rw [Nat.cast_sub (show loss≤Fintype.card D by omega)] at low
  change 2*((d-l)*part S r)≤l1 (sketch h r)+d*l1 r at low
  have le_l : 0≤l:=by positivity
  have le_d : 0≤d:=by positivity
  have four : 4*l≤d:=by dsimp [l,d];exact_mod_cast ld
  have rem := mul_le_mul_of_nonneg_left small le_d
  have core := mul_le_mul_of_nonneg_left (part_le S r) le_l
  have q:=mul_le_mul_of_nonneg_right four (part_nonneg univ r)
  change 4*l*l1 r≤d*l1 r at q
  have eq:=congrArg (fun j=>d*j) split_
  change d*(part S r+part Sᶜ r)=d*l1 r at eq
  change d*l1 r≤2*l1 (sketch h r)+4*d*part Uᶜ x
  nlinarith only [low,rem,core,q,eq]

end Paper7.NormalBarrier.SparseWalshCI.Decoding
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoding.compare

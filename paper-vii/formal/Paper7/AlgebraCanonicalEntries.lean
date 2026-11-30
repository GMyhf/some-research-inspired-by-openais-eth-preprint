import Paper7.AlgebraCanonicalLift

/-! The complete source table has no zero entries. Its normalized entry is
odd at the all-zero Boolean input only, so its normalized total is odd. -/

namespace Paper7.CanonicalLift

open scoped BigOperators

def ones (s : Bool×Bool) : ℕ := s.1.toNat+s.2.toNat
def oddFactor (h k : ℕ) (s : Bool×Bool) := if s.2 then 1+a h*2^k else 1
def sideOnes {h : ℕ} (u : Side h) := ∑i,ones (u i)
def sideOdd {h : ℕ} (u : Side h) := ∏i,oddFactor h i.val (u i)
def normalized (h : ℕ) (u v : Side h) := products h u v % 2^(4*h+1)
def zeroSide (h : ℕ) : Side h := fun _ => (false,false)

private theorem factor_pair (h k : ℕ) (s : Bool×Bool) :
    unaryPair h k s=2^(ones s)*oddFactor h k s := by
  rcases s with ⟨x,y⟩; cases x <;> cases y <;> simp [unaryPair,ones,oddFactor]; ring

theorem factor_all (h : ℕ) (u v : Side h) :
    products h u v=2^(sideOnes u+sideOnes v)*(sideOdd u*sideOdd v) := by
  simp only [products,factor_pair,Finset.prod_mul_distrib,sideOnes,sideOdd,Finset.prod_pow_eq_pow_sum,pow_add]
  ring

theorem ones_le {h : ℕ} (u : Side h) : sideOnes u ≤ 2*h := by
  have hi (i : Fin h) : ones (u i) ≤ 2 := by rcases u i with ⟨b,c⟩; cases b <;> cases c <;> decide
  calc
    _ ≤ ∑ _ : Fin h, 2 := Finset.sum_le_sum (fun i _ => hi i)
    _ = _ := by simp [Nat.mul_comm]

theorem odd_factor {h : ℕ} (u : Side h) : (sideOdd u : ZMod 2)=1 := by
  have hz : (2:ZMod 2)=0 := by decide
  have hi (i : Fin h) : ((oddFactor h i.val (u i) : ℕ) : ZMod 2)=1 := by
    by_cases hh : (u i).2 <;> simp [oddFactor,hh,a,hz]
  simp only [sideOdd,Nat.cast_prod,hi,Finset.prod_const_one]

theorem normalized_nonzero (h : ℕ) (u v : Side h) : normalized h u v≠0 := by
  intro hz
  have hd := Nat.dvd_of_mod_eq_zero (show products h u v % 2^(4*h+1)=0 from hz)
  let c := sideOnes u+sideOnes v
  have h₁ := ones_le u
  have h₂ := ones_le v
  have hc : c<4*h+1 := by dsimp [c]; omega
  have hp : 2^(4*h+1)=2^c*2^(4*h+1-c) := by rw [←pow_add]; congr 1; omega
  rw [factor_all,hp] at hd
  have hu : 2^(4*h+1-c) ∣ sideOdd u*sideOdd v := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) hd
  have ht : 2 ∣ sideOdd u*sideOdd v := (dvd_pow_self _ (show 4*h+1-c≠0 by omega)).trans hu
  have hk := (ZMod.natCast_eq_zero_iff _ _).mpr ht
  simp only [Nat.cast_mul,odd_factor,mul_one,one_ne_zero] at hk

theorem raw_nonzero (h b : ℕ) (u v : Side h) : raw h b u v≠0 :=
  Nat.mul_ne_zero (Nat.two_pow_pos _).ne' (normalized_nonzero _ _ _)

theorem odd_entry_iff (h : ℕ) (u v : Side h) :
    (normalized h u v : ZMod 2) = if u=zeroSide h ∧ v=zeroSide h then 1 else 0 := by
  classical
  have mod2 (x : ℕ) : ((x%2^(4*h+1) : ℕ) : ZMod 2)=(x:ZMod 2) := by
    apply ZMod.val_injective
    simp only [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega : 4*h+1≠0))]
  have hz : (2:ZMod 2)=0 := by decide
  have hp (s : Bool×Bool) (k : ℕ) : (unaryPair h k s : ZMod 2)=if s=(false,false) then 1 else 0 := by
    rcases s with ⟨x,y⟩; cases x <;> cases y <;> simp [unaryPair,hz]
  have hd (w : Side h) : (∀i,w i=(false,false)) ↔ w=zeroSide h := ⟨fun hh => funext hh,fun hh _ => hh ▸ rfl⟩
  simp only [normalized,mod2,products,Nat.cast_mul,Nat.cast_prod,hp,Fintype.prod_boole,hd]
  by_cases hu : u=zeroSide h <;> by_cases hv : v=zeroSide h <;> simp [hu,hv]

theorem total_is_odd (h : ℕ) : ((∑ u : Side h, ∑v : Side h, normalized h u v : ℕ) : ZMod 2)=1 := by
  classical
  simp only [Nat.cast_sum,odd_entry_iff,ite_and]
  simp [Finset.sum_ite_irrel]

#print axioms factor_all
#print axioms normalized_nonzero
#print axioms raw_nonzero
#print axioms odd_entry_iff
#print axioms total_is_odd

end Paper7.CanonicalLift

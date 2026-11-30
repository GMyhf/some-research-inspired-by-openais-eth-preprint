import Paper7.AlgebraCanonicalEntries
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! P5 source placements. All vertices have actual canonical products of
one odd and one even unary entry per binary port. The state sum ranges
over global wire assignments and not over independent local copies. -/

namespace Paper7.Placement

open scoped BigOperators

def unary (d : ℕ) (bit : Bool) : ℕ := if bit then 2*(1+2*d) else 1

def value {I : Type*} [Fintype I] (h : ℕ) (d : I→ℕ) (x : I→Bool) : ℕ :=
  (∏ i,unary (d i) (x i))%2^(4*h+1)

def ones {I : Type*} [Fintype I] (x : I→Bool) := ∑i,(x i).toNat

theorem canonical {I : Type*} [Fintype I] (h b : ℕ) (d : I→ℕ) (x : I→Bool) :
    2^b*value h d x<2^(CanonicalLift.creation h b) ∧
    (value h d x : ZMod (2^(4*h+1)))=∏i,(unary (d i) (x i):ZMod (2^(4*h+1))) := by
  constructor
  · have he : CanonicalLift.creation h b=b+(4*h+1) := by unfold CanonicalLift.creation; omega
    rw [he,pow_add]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  · change (((∏i,unary (d i) (x i))%2^(4*h+1):ℕ):ZMod (2^(4*h+1)))=_
    rw [ZMod.natCast_mod,Nat.cast_prod]

theorem content {I : Type*} [Fintype I] (h : ℕ) (hd : Fintype.card I≤4*h) (d : I→ℕ) (x : I→Bool) :
    ∃m,value h d x=2^(ones x)*m ∧ m%2=1 := by
  let oddPart (i : I) := if x i then 1+2*d i else 1
  let oddProd := ∏i,oddPart i
  have he (i : I) : unary (d i) (x i)=2^(x i).toNat*oddPart i := by
    cases e : x i <;> simp [unary,e,oddPart]
  have ho : ((oddProd:ℕ):ZMod 2)=1 := by
    have h2 : (2:ZMod 2)=0 := by decide
    have hi (i : I) : ((oddPart i:ℕ):ZMod 2)=1 := by cases e : x i <;> simp [oddPart,e,h2]
    simp only [oddProd,Nat.cast_prod,hi,Finset.prod_const_one]
  have hs : ones x≤Fintype.card I := by
    calc
      _ ≤ ∑ _ : I,1 := Finset.sum_le_sum (fun i _ => by cases x i <;> decide)
      _ = _ := by simp
  have hw : 2^(4*h+1)=2^(ones x)*2^(4*h+1-ones x) := by
    rw [←pow_add]; congr 1; omega
  refine ⟨oddProd%2^(4*h+1-ones x),?_,?_⟩
  · simp only [value,he,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hw]
    exact Nat.mul_mod_mul_left (2^ones x) oddProd (2^(4*h+1-ones x))
  · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega : 4*h+1-ones x≠0))]
    have hh := congrArg ZMod.val ho
    simpa [ZMod.val_natCast] using hh

theorem local_nonzero {I : Type*} [Fintype I] (h : ℕ) (hd : Fintype.card I≤4*h) (d : I→ℕ) (x : I→Bool) :
    value h d x≠0 ∧ padicValNat 2 (value h d x)=ones x := by
  obtain ⟨m,he,hm⟩ := content h hd d x
  have h0 : m≠0 := by omega
  have h2 : ¬2∣m := by omega
  rw [he,padicValNat.mul (Nat.two_pow_pos _).ne' h0,padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd h2,add_zero]
  exact ⟨Nat.mul_ne_zero (Nat.two_pow_pos _).ne' h0,rfl⟩

theorem local_parity {I : Type*} [Fintype I] (h : ℕ) (d : I→ℕ) (x : I→Bool) :
    (value h d x:ZMod 2)=if x=(fun _ => false) then 1 else 0 := by
  classical
  have hmod (z : ℕ) : ((z%2^(4*h+1):ℕ):ZMod 2)=(z:ZMod 2) := by
    apply ZMod.val_injective
    simp only [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega : 4*h+1≠0))]
  have hu (i : I) : (unary (d i) (x i):ZMod 2)=if x i=false then 1 else 0 := by
    have h2 : (2:ZMod 2)=0 := by decide
    cases e : x i <;> simp [unary,h2]
  simp only [value,hmod,Nat.cast_prod,hu,Fintype.prod_boole]
  simp [funext_iff]

theorem local_total {I : Type*} [Fintype I] [DecidableEq I] (h : ℕ) (d : I→ℕ) :
    ((∑x : I→Bool,value h d x:ℕ):ZMod 2)=1 := by
  classical
  simp [Nat.cast_sum,local_parity]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  {Port : V→Type*} [∀v,Fintype (Port v)]

def stateSum (wire : ∀v,Port v→E) (d : ∀v,Port v→ℕ) (h b : ℕ) : ℕ :=
  ∑ x : E→Bool, ∏v, (2^b*value h (d v) (x ∘ wire v))

theorem global_odd (wire : ∀v,Port v→E) (cover : ∀e,∃v p,wire v p=e)
    (d : ∀v,Port v→ℕ) (h b : ℕ) :
    ∃m,stateSum wire d h b=2^(b*Fintype.card V)*m ∧ m%2=1 := by
  classical
  let n := ∑x : E→Bool,∏v,value h (d v) (x ∘ wire v)
  refine ⟨n,?_,?_⟩
  · simp only [stateSum,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,←pow_mul,←Finset.mul_sum,n]
  · have hall (x : E→Bool) : (∀v, x ∘ wire v=fun _ => false) ↔ x=fun _ => false := by
      constructor
      · intro hh; funext e; obtain ⟨v,p,rfl⟩ := cover e
        exact congrFun (hh v) p
      · rintro rfl _; rfl
    have hpar : ((n:ℕ):ZMod 2)=1 := by
      simp only [n,Nat.cast_sum,Nat.cast_prod,local_parity,Fintype.prod_boole,hall]
      simp
    simpa [ZMod.val_natCast] using congrArg ZMod.val hpar

theorem global_valuation (wire : ∀v,Port v→E) (cover : ∀e,∃v p,wire v p=e)
    (d : ∀v,Port v→ℕ) (h b : ℕ) :
    stateSum wire d h b≠0 ∧ padicValNat 2 (stateSum wire d h b)=b*Fintype.card V := by
  obtain ⟨m,he,hm⟩ := global_odd wire cover d h b
  have h0 : m≠0 := by omega
  have h2 : ¬2∣m := by omega
  rw [he,padicValNat.mul (Nat.two_pow_pos _).ne' h0,padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd h2,add_zero]
  exact ⟨Nat.mul_ne_zero (Nat.two_pow_pos _).ne' h0,rfl⟩

theorem global_visible (wire : ∀v,Port v→E) (cover : ∀e,∃v p,wire v p=e)
    (d : ∀v,Port v→ℕ) (h b p : ℕ) (hp : b*Fintype.card V<p) :
    (stateSum wire d h b:ZMod (2^p))≠0 := by
  obtain ⟨hn,hv⟩ := global_valuation wire cover d h b
  intro hzero
  have hh := (padicValNat_dvd_iff_le (p:=2) hn).mp ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
  omega

#print axioms canonical
#print axioms content
#print axioms local_nonzero
#print axioms local_parity
#print axioms global_odd
#print axioms global_valuation
#print axioms global_visible

end Paper7.Placement

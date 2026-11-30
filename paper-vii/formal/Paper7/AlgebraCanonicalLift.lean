import Paper7.AlgebraCapacity
import Mathlib.Data.Nat.ModEq

/-! P5 creation semantics. The supplied entry is the canonical integer
representative of the product of the 4h actual Boolean unaries, scaled
only after taking that representative. -/

namespace Paper7.CanonicalLift

open scoped BigOperators

def q (h : ℕ) : ℕ := 2^h
def a (h : ℕ) : ℕ := 2*q h
def beta (h b : ℕ) : ℕ := b+2*h
def creation (h b : ℕ) : ℕ := b+4*h+1

def bits : (h : ℕ) → Fin (q h) → Fin h → Bool
  | 0, _ => Fin.elim0
  | h+1, i => Fin.snoc (α:=fun _ => Bool)
      (bits h ⟨i.val % q h,Nat.mod_lt _ (Nat.two_pow_pos _)⟩) (decide (q h ≤ i.val))

theorem bits_value (h : ℕ) (i : Fin (q h)) :
    (∑ k : Fin h, (if bits h i k then 2^k.val else 0 : ℕ))=i.val := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hi : i.val<2*q h := by simpa [q,pow_succ',Nat.mul_comm] using i.isLt
    rw [Fin.sum_univ_castSucc]
    simp only [bits,Fin.snoc_castSucc,Fin.snoc_last,Fin.coe_castSucc,Fin.val_last,ih,decide_eq_true_eq]
    change i.val % q h+(if q h ≤ i.val then q h else 0)=i.val
    by_cases ht : q h ≤ i.val
    · rw [if_pos ht,Nat.mod_eq_sub_mod ht,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [if_neg ht,Nat.mod_eq_of_lt (by omega),add_zero]

abbrev Side (h : ℕ) := Fin h → Bool×Bool

def unaryPair (h k : ℕ) (s : Bool×Bool) : ℕ :=
  (if s.1 then 2 else 1)*(if s.2 then 2*(1+a h*2^k) else 1)

def products (h : ℕ) (u v : Side h) : ℕ := (∏ k, unaryPair h k.val (u k))*(∏ k, unaryPair h k.val (v k))

def raw (h b : ℕ) (u v : Side h) : ℕ := 2^b*(products h u v % 2^(4*h+1))

def selected (h : ℕ) (i : Fin (q h)) : Side h := fun k => (!(bits h i k),bits h i k)

def oddPart (h : ℕ) (i : Fin (q h)) : ℕ := ∏ k : Fin h, (1+a h*(if bits h i k then 2^k.val else 0))

private theorem selected_prod (h : ℕ) (i : Fin (q h)) :
    (∏ k, unaryPair h k.val (selected h i k))=2^h*oddPart h i := by
  have he (k : Fin h) : unaryPair h k.val (selected h i k)=2*(1+a h*(if bits h i k then 2^k.val else 0)) := by
    cases hB : bits h i k <;> simp [unaryPair,selected,hB]
  simp only [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,oddPart]

private theorem nilpotent_product {R I : Type*} [CommRing R] [Fintype I] (c : R) (hc : c*c=0) (v : I→R) :
    (∏ i, (1+c*v i))=1+c*(∑ i,v i) := by
  classical
  have H (s : Finset I) : (∏ i ∈ s, (1+c*v i))=1+c*(∑i∈s,v i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hs ih =>
      rw [Finset.prod_insert hs,Finset.sum_insert hs,ih]
      calc
        _ = 1+c*(v x+∑i∈s,v i)+(c*c)*(v x*(∑i∈s,v i)) := by ring
        _ = _ := by rw [hc,zero_mul,add_zero]
  exact H Finset.univ

private theorem odd_mod (h : ℕ) (i : Fin (q h)) :
    (oddPart h i : ZMod (a h*q h))=1+(a h : ZMod (a h*q h))*i.val := by
  let R := ZMod (a h*q h)
  have hz : (a h : R)*(a h : R)=0 := by
    rw [← Nat.cast_mul, show a h*a h=(a h*q h)*2 by dsimp [a]; ring,Nat.cast_mul]
    simp [R]
  unfold oddPart
  rw [Nat.cast_prod]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  rw [nilpotent_product _ hz,← Nat.cast_sum,bits_value]

private theorem raw_linear_mod (h x : ℕ) :
    (1+a h*x)%(a h*q h)=1+a h*(x%q h) := by
  have hq : 0<q h := Nat.two_pow_pos _
  have ha : 1<a h := by dsimp [a]; omega
  have hlt : 1+a h*(x%q h)<a h*q h := by
    have hm := Nat.mul_le_mul_left (a h) (Nat.succ_le_of_lt (Nat.mod_lt x hq))
    rw [Nat.mul_succ] at hm
    omega
  have hh : 1+a h*x=(1+a h*(x%q h))+(a h*q h)*(x/q h) := by
    calc
      _ = 1+a h*((x%q h)+q h*(x/q h)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [hh,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]

theorem selected_raw (h b : ℕ) (i j : Fin (q h)) :
    raw h b (selected h i) (selected h j)=2^beta h b*(1+a h*((i.val+j.val)%q h)) := by
  let μ := a h*q h
  have hμ : μ=2^(2*h+1) := by
    simp [μ,a,q,pow_succ',show 2*h=h+h by omega,pow_add,mul_assoc]
  have hM : 2^(4*h+1)=2^(2*h)*μ := by rw [hμ,←pow_add]; congr 1; omega
  have hc : (a h : ZMod μ)*(a h : ZMod μ)=0 := by
    rw [← Nat.cast_mul, show a h*a h=μ*2 by dsimp [μ,a]; ring,Nat.cast_mul]
    simp
  have ho : ((oddPart h i*oddPart h j : ℕ) : ZMod μ)=((1+a h*(i.val+j.val) : ℕ) : ZMod μ) := by
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [show (↑(oddPart h i) : ZMod μ)=_ from odd_mod h i,show (↑(oddPart h j) : ZMod μ)=_ from odd_mod h j]
    calc
      _ = 1+(a h : ZMod μ)*(i.val+j.val)+((a h : ZMod μ)*(a h : ZMod μ))*(i.val*j.val) := by ring
      _ = _ := by rw [hc,zero_mul,add_zero]
  have hmod : (oddPart h i*oddPart h j)%μ=(1+a h*(i.val+j.val))%μ := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val ho
  have hp : products h (selected h i) (selected h j)=2^(2*h)*(oddPart h i*oddPart h j) := by
    rw [products,selected_prod,selected_prod,show 2*h=h+h by omega,pow_add]
    ring
  rw [raw,hp,hM,Nat.mul_mod_mul_left,hmod,raw_linear_mod,beta,pow_add,mul_assoc]

#print axioms bits_value
#print axioms selected_raw

end Paper7.CanonicalLift

import Paper7.FinitePrecisionProductEvaluation
import Mathlib.Tactic.FinCases

/-! Actual dense rank-one directions. Every entry survives above the
density guard, the first usable output precision is attained, and the
special-color contrast equals the ordinary edge-consistency indicator. -/

namespace Paper7.ProductContraction

open FinitePrecision
open scoped BigOperators

variable {J A R : Type} [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] [CommRing R]

def dense (ρ z : J→A) : ℤ := ∏ i,(2+(if z i=ρ i then 1 else 0))

def pin (R : Type) [Zero R] [One R] (ρ z : J→A) : R := if z=ρ then 1 else 0

omit [DecidableEq J] [Fintype A] in
theorem dense_product (ρ : J→A) : ProductTable (dense ρ) :=
  ⟨1,fun i v=>2+(if v=ρ i then 1 else 0),fun _=>(one_mul _).symm⟩

theorem dense_total (ρ : J→A) : total (dense ρ)=((2:ℤ)*Fintype.card A+1)^Fintype.card J := by
  have h : dense ρ=(fun x=>1*∏i,((2:ℤ)+if x i=ρ i then 1 else 0)) := by funext x;simp [dense]
  rw [h,total_product (1:ℤ) (fun i a=>2+if a=ρ i then 1 else 0)]
  simp [Finset.sum_add_distrib,mul_comm]

omit [DecidableEq J] [Fintype A] in
theorem dense_mod_two (ρ z : J→A) : (dense ρ z : ZMod 2)=pin (ZMod 2) ρ z := by
  classical
  have h2 : (2:ZMod 2)=0 := by decide
  simp only [dense,Int.cast_prod,Int.cast_add,Int.cast_ofNat,apply_ite,Int.cast_one,Int.cast_zero,h2,zero_add]
  by_cases h : z=ρ
  · simp [pin,h]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [pin,if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

omit [Fintype A] in
private theorem dense_power (ρ z : J→A) :
    ∃k≤Fintype.card J,∃t : ℤ,Odd t ∧ dense ρ z=2^k*t := by
  classical
  have h (s : Finset J) : ∃k≤s.card,∃t : ℤ,Odd t ∧
      (∏i∈s,((2:ℤ)+if z i=ρ i then 1 else 0))=2^k*t := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp,1,odd_one,by simp⟩
    | insert i s hi ih =>
      obtain ⟨k,hk,t,ht,he⟩ := ih
      rw [Finset.card_insert_of_notMem hi,Finset.prod_insert hi,he]
      by_cases h : z i=ρ i
      · refine ⟨k,by omega,3*t,(show Odd (3:ℤ) by decide).mul ht,?_⟩
        simp [h];ring
      · exact ⟨k+1,by omega,t,ht,by simp [h,pow_succ];ring⟩
  exact h Finset.univ

omit [Fintype A] in
theorem scaled_dense_nonzero (ρ z : J→A) (b p : ℕ) (hp : b+Fintype.card J<p) :
    ((((2:ℤ)^b*dense ρ z : ℤ) : Word p))≠0 := by
  intro hz
  obtain ⟨k,hk,t,ht,hT⟩ := dense_power ρ z
  have he := (ZMod.intCast_eq_intCast_iff ((2:ℤ)^b*dense ρ z) 0 (2^p)).mp (by simpa using hz)
  have hd : (2:ℤ)^p∣(2:ℤ)^b*dense ρ z := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Int.modEq_zero_iff_dvd] using he
  have h1 := (pow_dvd_pow (2:ℤ) (by omega : b+k+1≤p)).trans hd
  rw [hT,←mul_assoc,←pow_add,pow_succ] at h1
  have hx := (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^(b+k)≠0)).mp h1
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := ht
  omega

variable {E L U : Type} [Fintype E] [Fintype L] [Fintype U] [DecidableEq E]
  [DecidableEq L] [DecidableEq U]

def assignment {V : Type} (k : E→V) (ρ : ∀v,Ports k v→A) : E→A := fun i=>ρ (k i) ⟨i,rfl⟩

omit [Fintype A] [DecidableEq E] in
private theorem side_pin {V : Type} [Fintype V] [DecidableEq V] (k : E→V) (ρ : ∀v,Ports k v→A) (x : E→A) :
    sideValue k (fun v=>pin R (ρ v)) x = if x=assignment k ρ then 1 else 0 := by
  classical
  by_cases hx : x=assignment k ρ
  · have h (v : V) : (fun i : Ports k v=>x i)=ρ v := by
      funext i;rcases i with ⟨i,rfl⟩;rw [hx];rfl
    rw [if_pos hx,sideValue]
    exact Finset.prod_eq_one (fun v _=>if_pos (h v))
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have hne : (fun e : Ports k (k i)=>x e)≠ρ (k i) := fun h=>hi (congrFun h ⟨i,rfl⟩)
    rw [if_neg hx,sideValue]
    exact Finset.prod_eq_zero (Finset.mem_univ (k i)) (if_neg hne)

theorem pin_partition (l : E→L) (u : E→U) (ρ : ∀v,Ports l v→A) (σ : ∀v,Ports u v→A) :
    partition l u (fun v=>pin R (ρ v)) (fun v=>pin R (σ v))=
      if assignment l ρ=assignment u σ then 1 else 0 := by
  classical
  simp only [partition,side_pin,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- Dense inputs from any fixed global coloring attain the first possible
nonzero output width. -/
theorem first_visible (l : E→L) (u : E→U) (x : E→A) (b : ℕ) :
    let D := Fintype.card L+Fintype.card U
    let T (v:L) := dense (fun i : Ports l v=>x i)
    let W (v:U) := dense (fun i : Ports u v=>x i)
    (((partition l u (scaleTables l ((2:ℤ)^b) T) (scaleTables u ((2:ℤ)^b) W) : ℤ) :
        Word (b*D+1)))≠0 := by
  let D := Fintype.card L+Fintype.card U
  let T (v:L) := dense (fun i : Ports l v=>x i)
  let W (v:U) := dense (fun i : Ports u v=>x i)
  let φ := Int.castRingHom (ZMod 2)
  have hT : mapTables l φ T=(fun v=>pin (ZMod 2) (fun i : Ports l v=>x i)) := by
    funext v z;exact dense_mod_two _ _
  have hW : mapTables u φ W=(fun v=>pin (ZMod 2) (fun i : Ports u v=>x i)) := by
    funext v z;exact dense_mod_two _ _
  have hn : φ (partition l u T W)=1 := by
    rw [map_partition,hT,hW,pin_partition]
    exact if_pos (funext fun _=>rfl)
  dsimp only
  rw [partition_scale,←pow_mul]
  intro hz
  have hd : ((2:ℤ)^(b*D+1))∣(2:ℤ)^(b*D)*partition l u T W := by
    have e := (ZMod.intCast_eq_intCast_iff ((2:ℤ)^(b*D)*partition l u T W) 0 (2^(b*D+1))).mp
      (by simpa using hz)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Int.modEq_zero_iff_dvd] using e
  rw [pow_succ] at hd
  have he := (mul_dvd_mul_iff_left (pow_ne_zero (b*D) (by decide : (2:ℤ)≠0))).mp hd
  have hzero : φ (partition l u T W)=0 := by
    obtain ⟨z,hz⟩ := he
    rw [hz,map_mul,show φ 2=0 by decide,zero_mul]
  exact zero_ne_one (hzero.symm.trans hn)

omit [DecidableEq A] [DecidableEq L] [DecidableEq U] in
theorem below_threshold (l : E→L) (u : E→U) (b p : ℕ)
    (hp : p≤b*(Fintype.card L+Fintype.card U)) (T : Tables l A ℤ) (W : Tables u A ℤ) :
    (((partition l u (scaleTables l ((2:ℤ)^b) T) (scaleTables u ((2:ℤ)^b) W) : ℤ) : Word p))=0 := by
  rw [partition_scale,←pow_mul]
  have h := dvd_mul_of_dvd_left (pow_dvd_pow (2:ℤ) hp) (partition l u T W)
  rw [←Int.cast_zero (R := Word p),ZMod.intCast_eq_intCast_iff]
  simpa only [Int.modEq_zero_iff_dvd,Nat.cast_pow,Nat.cast_ofNat] using h

#print axioms dense_mod_two
#print axioms scaled_dense_nonzero
#print axioms pin_partition
#print axioms first_visible
#print axioms below_threshold

end Paper7.ProductContraction

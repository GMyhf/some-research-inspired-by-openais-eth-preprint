import Paper7.FinitePrecisionMarginals
import Paper7.FinitePrecisionLateKernel

/-! Native precisions for the product-table problem. Each raw entry may be
any integral lift of its input word. Only the normalized residue table
at the output-relevant precision has to factor. -/

namespace Paper7.ProductContraction

open FinitePrecision
open scoped BigOperators

variable {E L U V A R S : Type} [Fintype E] [Fintype L] [Fintype U] [Fintype V] [Fintype A]
  [DecidableEq E] [DecidableEq L] [DecidableEq U] [DecidableEq V] [DecidableEq A]
  [CommSemiring R] [CommSemiring S]

def mapTables (k : E→V) (φ : R→+*S) (T : Tables k A R) : Tables k A S := fun v x=>φ (T v x)

def scaleTables (k : E→V) (c : R) (T : Tables k A R) : Tables k A R := fun v x=>c*T v x

def sideLoss (k : E→V) := ∑v,(Fintype.card (Ports k v)-1)

omit [DecidableEq E] in
theorem degree_sum (k : E→V) : (∑v,Fintype.card (Ports k v))=Fintype.card E := by
  rw [←Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv k)

omit [DecidableEq E] in
theorem loss_count (k : E→V) (hn : ∀v,0<Fintype.card (Ports k v)) :
    sideLoss k+Fintype.card V=Fintype.card E := by
  calc
    _ = (∑v : V,(Fintype.card (Ports k v)-1))+(∑_v : V,(1:ℕ)) := by simp [sideLoss]
    _ = ∑v : V,((Fintype.card (Ports k v)-1)+1) := Finset.sum_add_distrib.symm
    _ = _ := by simp only [Nat.sub_add_cancel (hn _)];exact degree_sum k

omit [DecidableEq E] [DecidableEq A] in
theorem sum_scale {J : Type} [Fintype J] [DecidableEq J] (c : R) (T : (J→A)→R) :
    total (fun x=>c*T x)=c*total T := by simp [total,Finset.mul_sum]

theorem margin_scale {J : Type} [Fintype J] [DecidableEq J] (c : R) (T : (J→A)→R) (i : J) (a : A) :
    marginal (fun x=>c*T x) i a=c*marginal T i a := by simp [marginal,Finset.mul_sum,mul_ite]

omit [DecidableEq A] in
theorem den_scale (k : E→V) (c : R) (T : Tables k A R) :
    sideDen k (scaleTables k c T)=c^(sideLoss k)*sideDen k T := by
  have h (v : V) : total (scaleTables k c T v)=c*total (T v) := sum_scale c (T v)
  simp only [sideDen,h,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,sideLoss]

omit [DecidableEq L] [DecidableEq U] [DecidableEq A] in
theorem partition_scale (l : E→L) (u : E→U) (c : R) (T : Tables l A R) (W : Tables u A R) :
    partition l u (scaleTables l c T) (scaleTables u c W)=
      c^(Fintype.card L+Fintype.card U)*partition l u T W := by
  simp only [partition,sideValue,scaleTables,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    pow_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros;ring

omit [Fintype L] [Fintype U] in
theorem numerator_scale (l : E→L) (u : E→U) (c : R) (T : Tables l A R) (W : Tables u A R) :
    numerator l u (scaleTables l c T) (scaleTables u c W)=c^(2*Fintype.card E)*numerator l u T W := by
  have h (i : E) :
      (∑ a,portMarginal l (scaleTables l c T) i a*portMarginal u (scaleTables u c W) i a)=
        c^2*∑a,portMarginal l T i a*portMarginal u W i a := by
    have hL (a:A) : portMarginal l (scaleTables l c T) i a=c*portMarginal l T i a :=
      margin_scale c _ _ _
    have hU (a:A) : portMarginal u (scaleTables u c W) i a=c*portMarginal u W i a :=
      margin_scale c _ _ _
    simp only [hL,hU,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros;ring
  simp only [numerator,h,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,pow_mul]

omit [DecidableEq A] in
theorem denom_scale (l : E→L) (u : E→U) (c : R) (T : Tables l A R) (W : Tables u A R) :
    denominator l u (scaleTables l c T) (scaleTables u c W)=
      c^(sideLoss l+sideLoss u)*denominator l u T W := by
  rw [denominator,den_scale,den_scale,pow_add,denominator]
  ring

omit [DecidableEq L] [DecidableEq U] [DecidableEq A] in
theorem map_partition (l : E→L) (u : E→U) (φ : R→+*S) (T : Tables l A R) (W : Tables u A R) :
    φ (partition l u T W)=partition l u (mapTables l φ T) (mapTables u φ W) := by
  simp [partition,sideValue,mapTables]

omit [Fintype L] [Fintype U] in
theorem map_numerator (l : E→L) (u : E→U) (φ : R→+*S) (T : Tables l A R) (W : Tables u A R) :
    φ (numerator l u T W)=numerator l u (mapTables l φ T) (mapTables u φ W) := by
  simp [numerator,portMarginal,marginal,mapTables,apply_ite]

omit [DecidableEq A] in
theorem map_denominator (l : E→L) (u : E→U) (φ : R→+*S) (T : Tables l A R) (W : Tables u A R) :
    φ (denominator l u T W)=denominator l u (mapTables l φ T) (mapTables u φ W) := by
  simp [denominator,sideDen,total,mapTables]

private theorem odd_product {J : Type} [Fintype J] (g : J→ℤ) (h : ∀j,Odd (g j)) : Odd (∏j,g j) := by
  exact (Finset.prod_induction g (fun z=>Odd z) (fun _ _=>Odd.mul) odd_one (fun j _=>h j))

omit [DecidableEq A] in
theorem odd_denominator (l : E→L) (u : E→U) (T : Tables l A ℤ) (W : Tables u A ℤ)
    (hT : ∀v,Odd (total (T v))) (hW : ∀v,Odd (total (W v))) : Odd (denominator l u T W) :=
  (odd_product _ (fun v=>(hT v).pow)).mul (odd_product _ (fun v=>(hW v).pow))

/-- Actual full contraction and public terminal gate at p+ar bits.
The computation uses the lifted raw tables. T and W are their mathematical
normalized integer values. Their product promise is tested only in Word r. -/
theorem late_word_contraction (l : E→L) (u : E→U) (b r : ℕ)
    (hl : ∀v,0<Fintype.card (Ports l v)) (hu : ∀v,0<Fintype.card (Ports u v))
    (T : Tables l A ℤ) (W : Tables u A ℤ)
    (hT : ∀v,ProductTable (mapTables l (Int.castRingHom (Word r)) T v))
    (hW : ∀v,ProductTable (mapTables u (Int.castRingHom (Word r)) W v))
    (oT : ∀v,Odd (total (T v))) (oW : ∀v,Odd (total (W v))) :
    let B := b*(Fintype.card L+Fintype.card U)
    let a := b*(2*Fintype.card E-(Fintype.card L+Fintype.card U))
    let p := B+r
    let X := scaleTables l ((2:ℤ)^b) T
    let Y := scaleTables u ((2:ℤ)^b) W
    let N := numerator l u X Y*(blend ((2:ℤ)^a) (denominator l u X Y) r).1
    2^(a*r)∣(N : Word (a*r+p)).val ∧ publicShift p (a*r) (N : Word (a*r+p))=
      ((partition l u X Y : ℤ) : Word p) := by
  let D := Fintype.card L+Fintype.card U
  let k := sideLoss l+sideLoss u
  have hD : k+D=2*Fintype.card E := by
    have h1 := loss_count l hl
    have h2 := loss_count u hu
    dsimp [k,D];omega
  have hsub : 2*Fintype.card E-D=k := by omega
  let a := b*k
  let B := b*D
  let X := scaleTables l ((2:ℤ)^b) T
  let Y := scaleTables u ((2:ℤ)^b) W
  have hv : denominator l u X Y=(2:ℤ)^a*denominator l u T W := by
    rw [denom_scale,←pow_mul]
  have hnum : numerator l u X Y=(2:ℤ)^a*2^B*numerator l u T W := by
    rw [numerator_scale,←pow_mul,←hD,Nat.mul_add,pow_add]
  have hz : partition l u X Y=(2:ℤ)^B*partition l u T W := by rw [partition_scale,←pow_mul]
  let φ := Int.castRingHom (Word r)
  have he : φ (numerator l u T W)=φ (denominator l u T W*partition l u T W) := by
    rw [map_numerator,map_mul,map_partition,map_denominator]
    exact marginal_contraction l u _ _ hT hW hl hu
  have hid : numerator l u T W≡denominator l u T W*partition l u T W [ZMOD (2:ℤ)^r] := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      (ZMod.intCast_eq_intCast_iff _ _ (2^r)).mp he
  change let p := B+r
         let a' := b*(2*Fintype.card E-D)
         let N := numerator l u X Y*(blend ((2:ℤ)^a') (denominator l u X Y) r).1
         2^(a'*r)∣(N : Word (a'*r+p)).val ∧
           publicShift p (a'*r) (N : Word (a'*r+p))=((partition l u X Y : ℤ):Word p)
  rw [hsub]
  dsimp only
  rw [hz]
  exact public_terminal a B r _ _ _ _ _ (odd_denominator l u T W oT oW) hv hnum hid

#print axioms marginal_contraction
#print axioms late_word_contraction

end Paper7.ProductContraction

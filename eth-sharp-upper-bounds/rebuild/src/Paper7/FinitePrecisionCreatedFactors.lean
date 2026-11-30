import Paper7.FinitePrecisionNativeKernel
import Paper7.FinitePrecisionMarginalCircuit

/-! Recover binary port unaries once from the immutable creation-time words.
Their rational product promise is transported to every later working ring,
including widths greater than the creation precision. -/

namespace Paper7.CreatedFactors

open FinitePrecision ProductContraction TruncatedProbeMenu
open scoped BigOperators

variable {J:Type} [Fintype J] [DecidableEq J] {p b:ℕ} {R S:Type} [CommRing R] [CommRing S]

def normalize (b:ℕ) (T:(J→Bool)→Word p) (x:J→Bool) : ℤ := (((T x).val/2^b:ℕ):ℤ)

structure Valid (b:ℕ) (T:(J→Bool)→Word p) : Prop where
  divisible : ∀x,2^b∣(T x).val
  simple : ProductTable (fun x=>(normalize b T x:ℚ))
  odd : Odd (total (normalize b T))

theorem map_marginal (φ:R→+*S) (T:(J→Bool)→R) (i:J) (a:Bool) :
    marginal (fun x=>φ (T x)) i a=φ (marginal T i a) := by
  simp only [marginal,map_sum,apply_ite φ,map_zero]

theorem int_identity (T:(J→Bool)→ℤ) (simple:ProductTable (fun x=>(T x:ℚ)))
    (positive:0<Fintype.card J) (x:J→Bool) :
    (∏i,marginal T i (x i))=(total T)^(Fintype.card J-1)*T x := by
  let φ:=Int.castRingHom ℚ
  have he:=table_identity (fun x=>φ (T x)) simple positive x
  simp only [map_marginal,←map_prod,total,←map_sum,←map_pow,←map_mul] at he
  exact (Int.cast_inj (α:=ℚ)).mp he

def unary (T:(J→Bool)→Word p) (b:ℕ) (i:J) (a:Bool) : ℤ := marginal (normalize b T) i a

noncomputable def scalar (R:Type) [CommRing R] (T:(J→Bool)→Word p) (b:ℕ) : R :=
  (2:R)^b*(Ring.inverse ((total (normalize b T):ℤ):R))^(Fintype.card J-1)

theorem reassemble (φ:Base→+*R) (T:(J→Bool)→Word p) (v:Valid b T)
    (positive:0<Fintype.card J) (x:J→Bool) :
    ((T x).val:R)=scalar R T b*∏i,(unary T b i (x i):R) := by
  let τ:=total (normalize b T)
  let k:=Fintype.card J-1
  have hs : (T x).val=2^b*((T x).val/2^b) := (Nat.mul_div_cancel' (v.divisible x)).symm
  have hu : IsUnit (τ:R) := by
    simpa only [map_intCast] using (NativeCauchy.base_odd τ v.odd).map φ
  have he:=congrArg (fun z:ℤ=>(z:R)) (int_identity (normalize b T) v.simple positive x)
  simp only [Int.cast_prod,Int.cast_mul,Int.cast_pow] at he
  have hcast : ((T x).val:R)=(2:R)^b*(normalize b T x:R) := by
    have hc:=congrArg (fun n:ℕ=>(n:R)) hs
    simpa only [normalize,Int.cast_natCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hc
  simp only [hcast,scalar,unary,he]
  change _=(2:R)^b*Ring.inverse (τ:R)^k*((τ:R)^k*(normalize b T x:R))
  calc
    _=(2:R)^b*(Ring.inverse (τ:R)*(τ:R))^k*(normalize b T x:R) := by rw [Ring.inverse_mul_cancel _ hu,one_pow,mul_one]
    _=_ := by rw [mul_pow];ring

variable {E V:Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

def sideRaw (owner:E→V) (T:Tables owner Bool (Word p)) (x:E→Bool) : R :=
  ∏v,(T v (fun i=>x i)).val

noncomputable def sideScalar (owner:E→V) (T:Tables owner Bool (Word p)) (b:ℕ) : R :=
  ∏v,scalar R (T v) b

def port (owner:E→V) (T:Tables owner Bool (Word p)) (b:ℕ) (i:E) (a:Bool) : ℤ :=
  unary (T (owner i)) b ⟨i,rfl⟩ a

theorem side_reassemble (φ:Base→+*R) (owner:E→V) (T:Tables owner Bool (Word p))
    (v:∀a,Valid b (T a)) (positive:∀a,0<Fintype.card (Ports owner a)) (x:E→Bool) :
    sideRaw (R:=R) owner T x=sideScalar owner T b*∏i,(port owner T b i (x i):R) := by
  unfold sideRaw sideScalar
  simp_rw [reassemble φ _ (v _) (positive _)]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [←((Equiv.sigmaFiberEquiv owner).prod_comp (fun i=>(port owner T b i (x i):R))),Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  rintro ⟨i,rfl⟩ _
  rfl

#print axioms int_identity
#print axioms reassemble
#print axioms side_reassemble

end Paper7.CreatedFactors

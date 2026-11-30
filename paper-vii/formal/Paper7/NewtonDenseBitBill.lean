import Paper7.NewtonDenseMaterialized

/-! Bit pricing for the original dense input. Arithmetic is implemented with
the checked binary row blocks; structural vector operations read, write, or
increment one bounded address. The index decoder and odd inverse contribute
their own actual row/gate counts. -/

namespace Paper7.DenseNewton.AddressArithmetic

open Paper7.FinitePrecision Paper7.TreeDescent
open scoped BigOperators

def pointerWidth (w : ℕ) := 8*(w+1)

def pointerFee (w : ℕ) := (copyRowsAt w).length+(addRowsAt w).length+3*(w+1)

def schoolbook (w : ℕ) :=
  (divRows w).length+(mulRowsAt w).length+(subRowsAt w).length+(addRowsAt w).length+
    (copyRowsAt w).length+8*(w+1)^2

theorem fees (w : ℕ) : pointerFee w ≤ 10*(w+1) ∧ schoolbook w ≤ 80*(w+1)^2 ∧
    (mulRowsAt w).length+3*w*(w+1) ≤ schoolbook w ∧
    (divRows w).length+4*w*(w+1) ≤ schoolbook w := by
  obtain ⟨d,m,a,s,c⟩ := primitive_cost w
  unfold pointerFee schoolbook
  rw [d,m,a,s,c]
  constructor
  · omega
  constructor
  · nlinarith
  constructor <;> nlinarith

def references (ns : List ℕ) := Traffic.transform ns+3*Traffic.tensor ns+(ns.length+1)*ns.prod

def arithmetic (r : ℕ) (n : Fin r → ℕ) (p a : ℕ) (f : Box n → Word p) :=
  let C := coefficients r n p a f
  C.subtractions+C.factorialProducts+C.stripTests+C.coefficientOperations+
    (build r n p a f).gates+(r+3)*C.queries

def bitWork (r : ℕ) (n : Fin r → ℕ) (p a : ℕ) (f : Box n → Word p) :=
  let w := width (a+p) n
  let ns := shape r n
  let B := ns.prod
  references ns*pointerFee (pointerWidth w)+arithmetic r n p a f*schoolbook w+
    (strides w ns).operations+B*(decode w (desired ns) 0).operations+
    B*(WordSimulation.inverseCircuit (a+p) (Nat.clog 2 (a+p))).gates

def volumeWork (r : ℕ) (n : Fin r → ℕ) (K : ℕ) :=
  (∏ i,n i)*(∑ i,n i)+(r+1)*(∏ i,n i)*(Nat.clog 2 K+1)

theorem reference_bound (ns : List ℕ) (pos : Traffic.Positive ns) :
    references ns ≤ 131*(ns.length+1)*ns.prod*(ns.sum+1) := by
  have t := Traffic.transform_bound ns pos
  have v := Traffic.tensor_bound ns pos
  unfold references
  calc
    _ ≤ 100*(ns.length+1)*ns.prod*(ns.sum+1)+3*(10*(ns.length+1)*ns.prod)+(ns.length+1)*ns.prod := by omega
    _ ≤ _ := by ring_nf; omega

theorem arithmetic_bound (r : ℕ) (n : Fin r → ℕ) (pos : ∀i,0<n i) (p a : ℕ) (f : Box n → Word p) :
    arithmetic r n p a f + r +(∏ i,n i)*r ≤ 20*volumeWork r n (a+p) := by
  let B := ∏i,n i
  let S := ∑i,n i
  let L := Nat.clog 2 (a+p)
  have good : 0<B := Finset.prod_pos fun i _ => pos i
  obtain ⟨q,d,fa,_,co⟩ := word_costs r n p a f
  have st := prepare_linear (a+p) (shape r n)
  change (coefficients r n p a f).stripTests ≤ 2*(shape r n).sum at st
  rw [(shape_size r n).2] at st
  dsimp only [arithmetic]
  rw [built r n pos p a f,numerator_gates,q,fa,co]
  change _ ≤ 20*(B*S+(r+1)*B*(L+1))
  change _ ≤ B*S at d
  calc
    _ ≤ B*S+S+2*S+B*(r+2+3*L)+(2*S+(r+2)*B)+(r+3)*B+r+B*r := by
      dsimp only [B,S,L] at *
      omega
    _ ≤ _ := by
      obtain ⟨u,eu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt good)
      rw [eu]
      simp only [Nat.succ_eq_add_one]
      ring_nf
      omega

theorem reference_scale (r : ℕ) (n : Fin r → ℕ) (K : ℕ) : r+1≤width K n := by
  have two : 2≤largest n := le_max_left ..
  have small := Nat.lt_size_self (largest n)
  have size : 1≤(largest n).size := by
    by_contra! neg
    rw [show (largest n).size=0 by omega,pow_zero] at small
    omega
  unfold width
  have h := Nat.mul_le_mul_left r size
  omega

private theorem desired_count (ns : List ℕ) : (desired ns).length=ns.length := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [desired,ih]

theorem original_bit_bound (r : ℕ) (n : Fin r → ℕ) (pos : ∀i,0<n i) (p a : ℕ) (f : Box n → Word p) :
    bitWork r n p a f ≤ 20000*volumeWork r n (a+p)*(width (a+p) n+1)^2 := by
  let K := a+p
  let W := width K n
  let T := volumeWork r n K
  let ns := shape r n
  let B := ∏ i,n i
  let S := ∑ i,n i
  let L := Nat.clog 2 K
  obtain ⟨_,price,mul,div⟩ := fees W
  have ptr : pointerFee (pointerWidth W) ≤ 90*(W+1) := (fees (pointerWidth W)).1.trans (by unfold pointerWidth; omega)
  have base : B*(S+1) ≤ T := by dsimp [T,volumeWork,B,S]; ring_nf; omega
  have rounds : B*(L+1) ≤ T := by dsimp [T,volumeWork,B,L]; ring_nf; omega
  have cap : K≤W := by dsimp [W,width]; omega
  have ran := reference_scale r n K
  have ref := reference_bound ns (shape_positive r n pos)
  have sv : ns.prod=B := (shape_size r n).1
  have sm : ns.sum=S := (shape_size r n).2
  have ln : ns.length=r := shape_length r n
  rw [sv,sm,ln] at ref
  have addr : references ns * pointerFee (pointerWidth W) ≤ 11790*T*(W+1)^2 := by
    calc
      _ ≤ (131*(r+1)*B*(S+1))*(90*(W+1)) := Nat.mul_le_mul ref ptr
      _ = 11790*(B*(S+1))*(r+1)*(W+1) := by ring
      _ ≤ 11790*T*(W+1)*(W+1) := by gcongr; exact (Nat.le_succ r).trans ran
      _ = _ := by ring
  have ar := arithmetic_bound r n pos p a f
  have arrays : arithmetic r n p a f*schoolbook W+(strides W ns).operations+
      B*(decode W (desired ns) 0).operations ≤ 1600*T*(W+1)^2 := by
    rw [strides_cost,decode_cost,desired_count,ln]
    calc
      _ ≤ arithmetic r n p a f*schoolbook W + r*schoolbook W+B*(r*schoolbook W) := by gcongr
      _ = (arithmetic r n p a f+r+B*r)*schoolbook W := by ring
      _ ≤ (20*T)*(80*(W+1)^2) := Nat.mul_le_mul ar price
      _ = _ := by ring
  have inverse := binaryInverse_gates K
  have powcap := Nat.pow_le_pow_left (Nat.succ_le_succ cap) 2
  have inv : B*(WordSimulation.inverseCircuit K L).gates ≤ 82*T*(W+1)^2 := by
    calc
      _ ≤ B*(2+L*(80*(K+1)^2)) := Nat.mul_le_mul_left _ inverse
      _ ≤ B*((L+1)*(82*(W+1)^2)) := by
        apply Nat.mul_le_mul_left
        calc
          _ ≤ 2+L*(80*(W+1)^2) := by gcongr
          _ ≤ _ := by ring_nf; omega
      _ = (B*(L+1))*(82*(W+1)^2) := by ring
      _ ≤ T*(82*(W+1)^2) := Nat.mul_le_mul_right _ rounds
      _ = _ := by ring
  change references ns*pointerFee (pointerWidth W)+arithmetic r n p a f*schoolbook W+
    (strides W ns).operations+ns.prod*(decode W (desired ns) 0).operations+
    ns.prod*(WordSimulation.inverseCircuit K L).gates ≤ 20000*T*(W+1)^2
  rw [sv]
  calc
    _ = references ns*pointerFee (pointerWidth W)+
      (arithmetic r n p a f*schoolbook W+(strides W ns).operations+B*(decode W (desired ns) 0).operations)+
      B*(WordSimulation.inverseCircuit K L).gates := by ring
    _ ≤ 11790*T*(W+1)^2+1600*T*(W+1)^2+82*T*(W+1)^2 := Nat.add_le_add (Nat.add_le_add addr arrays) inv
    _ ≤ _ := by ring_nf; omega

end Paper7.DenseNewton.AddressArithmetic
#print axioms Paper7.DenseNewton.AddressArithmetic.original_bit_bound

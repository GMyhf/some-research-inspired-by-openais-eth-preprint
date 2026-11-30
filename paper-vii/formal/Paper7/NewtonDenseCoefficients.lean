import Paper7.NewtonDenseBox
import Paper7.NewtonDenseInverse

/-! The coefficient builder stores one factorial-prefix row per axis, then
uses only the actual computed difference and these stored rows at a node. -/

namespace Paper7.DenseNewton

open Paper7.FinitePrecision
open scoped BigOperators

@[reducible] def Bank (K : ℕ) : List ℕ → Type
  | [] => Unit
  | n :: ns => FactorTable K n × Bank K ns

structure Preparation (K : ℕ) (ns : List ℕ) where
  bank : Bank K ns
  products : ℕ
  tests : ℕ

def prepare (K : ℕ) : (ns : List ℕ) → Preparation K ns
  | [] => ⟨(), 0, 0⟩
  | n :: ns =>
    let row := factorials K n
    let tail := prepare K ns
    ⟨(row, tail.bank), row.modularProducts+tail.products, row.bitTests+tail.tests⟩

theorem preparation_cost (K : ℕ) (ns : List ℕ) :
    (prepare K ns).products=ns.sum ∧ (prepare K ns).tests ≤ (ns.map (fun n => n*n.size)).sum := by
  induction ns with
  | nil => simp [prepare]
  | cons n ns ih =>
    obtain ⟨count,tests⟩ := factorials_cost K n
    simp only [prepare, List.sum_cons, List.map_cons, count, ih.1, true_and]
    exact Nat.add_le_add tests ih.2

def factorAt (K : ℕ) : (ns : List ℕ) → Bank K ns → Point ns → Work (Factor K)
  | [], _, _ => ⟨one K, 0⟩
  | n :: ns, bank, k =>
    let tail := factorAt K ns bank.2 k.2
    let i : Fin (n+1) := k.1.castSucc
    ⟨combine bank.1.entries[i] tail.value, tail.operations+1⟩

def factorialProduct : (ns : List ℕ) → Point ns → ℕ
  | [], _ => 1
  | _ :: ns, x => x.1.val.factorial * factorialProduct ns x.2

theorem factorAt_value (K : ℕ) (ns : List ℕ) (k : Point ns) :
    Represents (factorAt K ns (prepare K ns).bank k).value (factorialProduct ns k) ∧
      (factorAt K ns (prepare K ns).bank k).operations = ns.length := by
  induction ns with
  | nil => exact ⟨one_represents K, rfl⟩
  | cons n ns ih =>
    obtain ⟨ht,ct⟩ := ih k.2
    exact ⟨combine_represents (factorials_value K n k.1.castSucc) ht,
      by simp [factorAt, prepare, ct]⟩

theorem factorialProduct_eq (r : ℕ) (n : Fin r → ℕ) (k : Point (shape r n)) :
    factorialProduct (shape r n) k = factorialWeight (address r n k) := by
  induction r with
  | zero => simp [shape, factorialProduct, factorialWeight]
  | succ r ih =>
    rcases k with ⟨k, ks⟩
    rw [factorialWeight, Fin.prod_univ_succ]
    exact congrArg (k.val.factorial * ·) (ih (fun i => n i.succ) ks)

def scaled (a p : ℕ) (v : Word p) : Word (a+p) := (2^a*v.val : ℕ)

theorem scaled_cast (p a : ℕ) (z : ℤ) :
    scaled a p (z : Word p) = ((2^a*z : ℤ) : Word (a+p)) := by
  have eq : (((z : Word p).val : ℤ) : Word p) = (z : Word p) := by simp
  have h := (ZMod.intCast_eq_intCast_iff _ _ (2^p)).mp eq
  have h' := h.mul_left' (c:=(2:ℤ)^a)
  have equality : (((2:ℤ)^a * ((z : Word p).val : ℤ) : ℤ) : Word (a+p)) =
      ((2^a*z : ℤ) : Word (a+p)) :=
    (ZMod.intCast_eq_intCast_iff _ _ (2^(a+p))).mpr (by
      simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_add, Nat.cast_mul] using h')
  simpa [scaled] using equality

def makeCoefficient (K : ℕ) (ns : List ℕ) (bank : Bank K ns) (k : Point ns) (z : Word K) :
    Work (Word K) :=
  let f := factorAt K ns bank k
  ⟨coefficient f.value z, f.operations + 2 + 3*Nat.clog 2 K⟩

structure Coefficients (p a : ℕ) (ns : List ℕ) where
  table : Table (Word (a+p)) ns
  queries : ℕ
  subtractions : ℕ
  factorialProducts : ℕ
  stripTests : ℕ
  coefficientOperations : ℕ

def coefficients (r : ℕ) (n : Fin r → ℕ) (p a : ℕ) (f : Box n → Word p) :
    Coefficients p a (shape r n) :=
  let dif := differences r n p f
  let bank := prepare (a+p) (shape r n)
  let out := sample (shape r n) (fun k => makeCoefficient (a+p) (shape r n) bank.bank k
    (scaled a p (entry (shape r n) dif.2.value k)))
  ⟨out.value, dif.1, dif.2.operations, bank.products, bank.tests, out.operations⟩

theorem shape_length (r : ℕ) (n : Fin r → ℕ) : (shape r n).length=r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [shape, ih]

theorem coefficients_correct (r : ℕ) (n : Fin r → ℕ) (p a : ℕ) (f : Box n → Word p)
    (lift : Box n → ℤ) (h : ∀ x, (lift x : Word p)=f x) (allowed : terminalPrice p lift ≤ a)
    (k : Box n) :
    (factorialWeight k : Word (a+p)) *
      entry (shape r n) (coefficients r n p a f).table ((address r n).symm k) =
        ((2^a*mixedDifference lift k : ℤ) : Word (a+p)) := by
  let s := shape r n
  let key := (address r n).symm k
  have d := (original_differences r n p f lift h).2.2 k
  have factors := (factorAt_value (a+p) s key).1
  rw [show factorialProduct s key = factorialWeight k by
    rw [factorialProduct_eq, Equiv.apply_symm_apply]] at factors
  have possible := (hasNumerator_iff ..).mp ((terminal_iff_numerator ..).mp
    ((terminal_iff_price_le ..).mpr allowed)) k
  obtain ⟨value, eq⟩ := possible
  have feasible : ∃ b : Word (a+p), (factorialWeight k : Word (a+p))*b=
      ((2^a*mixedDifference lift k : ℤ) : Word (a+p)) := by
    refine ⟨(value : Word (a+p)), ?_⟩
    have castEq := (ZMod.intCast_eq_intCast_iff _ _ (2^(a+p))).mpr (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using eq)
    simpa only [Int.cast_mul, Int.cast_natCast] using castEq
  simp only [coefficients, sample_entry, makeCoefficient, d, scaled_cast]
  exact coefficient_correct _ factors _ feasible

end Paper7.DenseNewton

#print axioms Paper7.DenseNewton.preparation_cost
#print axioms Paper7.DenseNewton.coefficients_correct

import Paper7.FinitePrecisionCyclicMaximum
import Paper7.LowerNewtonOriginal
import Paper7.FinitePrecisionCyclicBinomialWork

/-! Periodic table acquisition, retained cyclic indices and the shared
forward-substitution arithmetic applied to the actual wrapped sampler. -/
namespace Paper7.FinitePrecision.CyclicWork

open scoped BigOperators
open TreeDescent.Elimination TreeDescent.Elimination.Computation

variable {r K : ℕ}

theorem cyclic_lower (s a b : Fin r → ℕ) (h : ∀ i, a i≤b i) :
    jointCyclicOrder s a≤jointCyclicOrder s b :=
  Finset.sum_le_sum (fun i _ => Nat.sub_le_sub_right (Nat.div_le_div_right (h i)) 1)

theorem cyclic_zero (s : Fin r → ℕ) : jointCyclicOrder s 0=0 := by simp [jointCyclicOrder,cyclicLoss]

theorem cyclic_box (s n : Fin r → ℕ) {p : ℕ} (h : jointCyclicOrder s n<p) (i : Fin r) :
    n i ≤ peak (s i) (p-1) := by
  have component : cyclicLoss (s i) (n i)≤jointCyclicOrder s n :=
    Finset.single_le_sum (f:=fun j => cyclicLoss (s j) (n j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have lim : cyclicLoss (s i) (n i)≤p-1 := by omega
  apply (order_le_peak (s i) (n i)).trans
  dsimp only [peak]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right lim 2)) 1

abbrev support (s : Fin r → ℕ) (p : ℕ) :=
  {k : ClosedBox (fun i => peak (s i) (p-1)) // jointCyclicOrder s (fun i => (k i).val)<p}

def position {s : Fin r → ℕ} {p : ℕ} (k : support s p) : LowerNewton.Node r (maxCyclicDegree s p) :=
  fun i => ⟨(k.val i).val,Nat.lt_succ_of_le ((Finset.single_le_sum
    (f := fun j => (k.val j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (joint_degree_bound _ _ _ k.property))⟩

theorem position_injective {s : Fin r → ℕ} {p : ℕ} : Function.Injective (@position _ s p) := by
  intro a b h
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact congrArg (fun z : Fin (maxCyclicDegree s p+1) => z.val) (congrFun h i)

def acquire (s : Fin r → ℕ) {p : ℕ} (program : CyclicInputs s → Computation (Word p)) :
    Computation (CyclicInputs s → Word p) := ⟨fun g => (program g).value, ∑ g, (program g).steps⟩

theorem full_table_bits (s : Fin r → ℕ) {p T : ℕ} (program : CyclicInputs s → Computation (Word p))
    (clock : ∀ g, (program g).steps≤T) :
    (acquire s program).steps ≤ (∏ i, 2^(s i+1))*T := by
  change (∑ g, (program g).steps)≤_
  calc
    _ ≤ (∑ _ : CyclicInputs s, T) := Finset.sum_le_sum (fun g _ => clock g)
    _ = _ := by simp [CyclicInputs,Fintype.card_pi,Word,ZMod.card]

def samples (s : Fin r → ℕ) {p d : ℕ} (table_ : CyclicInputs s → Word p) (ν : LowerNewton.Node r d) :
    Vector (Word p) 1 := #v[table_ (fun i => ((ν i).val : Word (s i+1)))]

def coefficient {s : Fin r → ℕ} {p : ℕ} (table_ : CyclicInputs s→Word p) (k : support s p) : Word p :=
  (cyclicMixed s (fun i => (k.val i).val) (fun z => (table_ z).val) 0 : ℤ)

theorem supported_expansion (s : Fin r → ℕ) {p : ℕ} (hp : 0<p) (table_ : CyclicInputs s→Word p)
    (x : Fin r → ℕ) :
    (∑ k : support s p, (∏ i, (x i).choose (k.val i).val : Word p)*coefficient table_ k) =
    table_ (fun i => (x i : Word (s i+1))) := by
  classical
  let pred_ (k : ClosedBox (fun i => peak (s i) (p-1))) := jointCyclicOrder s (fun i => (k i).val)<p
  let term_ (k : ClosedBox (fun i => peak (s i) (p-1))) :=
    (∏ i, ((x i).choose (k i).val : Word p)) * (cyclicMixed s (fun i => (k i).val) (fun z => (table_ z).val) 0 : Word p)
  have restrict_ := (Finset.sum_subtype (p:=pred_) (F:=inferInstanceAs (Fintype (support s p))) (Finset.univ.filter pred_) (fun k => by simp) term_).symm
  rw [Finset.sum_filter] at restrict_
  apply restrict_.trans
  have e := global_cyclic_newton s p hp (fun z => ((table_ z).val : ℤ)) x
  simpa only [pred_,term_,binomial,Int.cast_prod,Int.cast_natCast,ZMod.natCast_zmod_val] using e

def nodeVector {s : Fin r → ℕ} {p : ℕ} (e : Fin K ≃ support s p) :=
  Vector.ofFn (fun j => position (e j))

theorem computed_coefficients (s : Fin r → ℕ) {p : ℕ} (hp : 0<p)
    (table_ : CyclicInputs s → Word p) (e : Fin K ≃ support s p) (ordered : LowerNewton.Ordered (nodeVector e))
    (i : Fin K) : (LowerNewton.run (nodeVector e) (samples s table_)).output[i][0] = coefficient table_ (e i) := by
  let c (j : ℕ) (_ : Fin 1) := if h:j<K then coefficient table_ (e ⟨j,h⟩) else 0
  have expansion (a : Fin K) (t : Fin 1) : (samples s table_ (nodeVector e)[a])[t] =
      ∑ j : Fin K, LowerNewton.basis (Word p) (nodeVector e)[a] (nodeVector e)[j]*c j.val t := by
    have ht : t=0 := Fin.ext (by omega)
    subst t
    let x (v : Fin r) := ((nodeVector e)[a] v).val
    let cash (k : support s p) := (∏ v, ((x v).choose (k.val v).val : Word p))*coefficient table_ k
    calc
      _ = table_ (fun v => (x v : Word (s v+1))) := rfl
      _ = ∑ k : support s p, cash k := (supported_expansion _ hp table_ x).symm
      _ = ∑ j : Fin K, cash (e j) := (Equiv.sum_comp e cash).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [cash,x,c,dif_pos j.isLt,LowerNewton.basis,nodeVector,Fin.getElem_fin,Vector.getElem_ofFn]
        rfl
  simpa only [c,dif_pos i.isLt] using LowerNewton.original (nodeVector e) ordered (samples s table_) c expansion i 0

theorem preprocessing_words (s : Fin r → ℕ) {p : ℕ} (table_ : CyclicInputs s → Word p)
    (e : Fin K ≃ support s p) :
    let out := LowerNewton.run (nodeVector e) (samples s table_)
    out.acquisitions=K ∧ out.pascalAdditions+out.substitutionOps ≤
      3*(r+1)*(K+maxCyclicDegree s p+1)^2 := by
  obtain ⟨calls,additions,solve⟩ := LowerNewton.original_cost (nodeVector e) (samples s table_)
  refine ⟨calls,?_⟩
  rw [additions,solve]
  let D := maxCyclicDegree s p
  have nc := Nat.choose_le_pow K 2
  change D*D+K.choose 2*(r+2*1)≤3*(r+1)*(K+D+1)^2
  let A := K+D+1
  have ha : K^2≤A^2 := Nat.pow_le_pow_left (by dsimp [A];omega) 2
  have hd : D^2≤A^2 := Nat.pow_le_pow_left (by dsimp [A];omega) 2
  calc
    _ ≤ A^2+A^2*(r+2) := Nat.add_le_add (by simpa only [pow_two] using hd) (Nat.mul_le_mul_right _ (nc.trans ha))
    _ = (r+3)*A^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end Paper7.FinitePrecision.CyclicWork

#print axioms Paper7.FinitePrecision.CyclicWork.computed_coefficients
#print axioms Paper7.FinitePrecision.CyclicWork.preprocessing_words

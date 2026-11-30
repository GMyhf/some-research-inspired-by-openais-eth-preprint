import Paper7.FinitePrecisionCyclicEnumeration
import Paper7.FinitePrecisionCyclicBinomialRows

/-! Evaluate the finite periodic Newton polynomial on canonical word inputs.
All integer binomial prefixes are shared by all retained terms. -/
namespace Paper7.FinitePrecision.CyclicWork

open scoped BigOperators
open TreeDescent.Elimination TreeDescent.Elimination.Computation
open NormalBarrier.SparseWalshCI.BitRows

def foldWords {p : ℕ} (op : Op) (f : Word p → Word p → Word p) (unit : Word p) :
    (n : ℕ) → (Fin n → Computation (Word p)) → Computation (Word p)
  | 0, _ => pure unit
  | n+1, V => (V 0).bind fun u => (foldWords op f unit n (fun i => V i.succ)).bind fun v =>
      kernel op p (f u v)

theorem fold_bits {p : ℕ} (op : Op) (f : Word p → Word p → Word p) (u : Word p) (n q : ℕ)
    (V : Fin n → Computation (Word p)) (h : ∀ i, (V i).steps≤q) :
    (foldWords op f u n V).steps ≤ n*(q+20*(p+1)^2) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change (V 0).steps+((foldWords op f u n _).steps+(code op p).length)≤_
    have tail := ih (fun i => V i.succ) (fun i => h i.succ)
    have head := h 0
    have fee_ := fee op p
    rw [Nat.succ_mul]
    omega

theorem product_value {p : ℕ} (n : ℕ) (V : Fin n → Computation (Word p)) :
    (foldWords .mul (·*·) 1 n V).value=∏ i, (V i).value := by
  induction n with
  | zero => simp [foldWords,Computation.pure]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    change (V 0).value*(foldWords .mul (·*·) 1 n _).value=_
    rw [ih]

theorem sum_value {p : ℕ} (n : ℕ) (V : Fin n → Computation (Word p)) :
    (foldWords .add (·+·) 0 n V).value=∑ i, (V i).value := by
  induction n with
  | zero => simp [foldWords,Computation.pure]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change (V 0).value+(foldWords .add (·+·) 0 n _).value=_
    rw [ih]

variable {r : ℕ}

def largest (s : Fin r → ℕ) := Finset.univ.sup (fun i => s i+1)

def words {s : Fin r → ℕ} {p : ℕ} (x : CyclicInputs s) :=
  let D := maxCyclicDegree s p
  let L := width (largest s) D
  table fun i : Fin r => bank L (x i).val D

/-- Reading an integer into a residue word copies its low bits with zero padding. -/
def residue (p L x : ℕ) : Computation (Word p) := ⟨(x : Word p),p+L+1⟩

theorem residue_bits (p L x : ℕ) : NativeBinary.encode p (residue p L x).value=BitStream.low p x [] :=
  NativeBinary.encode_cast p x

def termValue {p D : ℕ} (L : ℕ) (B : Fin r→Fin (D+1)→ℕ) (k : LowerNewton.Node r D) (c : Word p) :=
  (foldWords .mul (·*·) 1 r (fun i => residue p L (B i (k i)))).bind fun a =>
    kernel .mul p (a*c)

def evaluation (s : Fin r → ℕ) (p : ℕ) (x : CyclicInputs s)
    (output : Vector (Vector (Word p) 1) (traversal s p).rows.length) :=
  let D := maxCyclicDegree s p
  let L := width (largest s) D
  (words (p:=p) x).bind fun B => foldWords .add (·+·) 0 (traversal s p).rows.length fun j =>
    termValue L B (position (indices s p j)) output[j][0]

theorem evaluation_value (s : Fin r → ℕ) (p : ℕ) (x : CyclicInputs s)
    (out : Vector (Vector (Word p) 1) (traversal s p).rows.length) :
    (evaluation s p x out).value=
      ∑ j : Fin (traversal s p).rows.length, (∏ i, ((x i).val.choose ((indices s p j).val i).val : Word p))*out[j][0] := by
  dsimp only [evaluation,Computation.bind]
  rw [sum_value]
  apply Finset.sum_congr rfl
  intro j _
  change (foldWords .mul (·*·) 1 r _).value*out[j][0]=_
  rw [product_value]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change (((bank _ (x i).val _).value (position (indices s p j) i) : ℕ) : Word p)=_
  rw [bank_value]
  rfl

theorem evaluate_program {p : ℕ} (s : Fin r → ℕ) (hp : 0<p)
    (program : CyclicInputs s→Computation (Word p)) (x : CyclicInputs s) :
    (evaluation s p x (prepare s program).output).value=(program x).value := by
  rw [evaluation_value]
  simp_rw [prepared s hp program]
  let F (z : CyclicInputs s) := (program z).value
  let f (k : support s p) := (∏ i, ((x i).val.choose (k.val i).val : Word p))*coefficient F k
  change (∑ j, f (indices s p j))=_
  rw [Equiv.sum_comp]
  have same : (fun i => (((x i).val : ℕ) : Word (s i+1)))=x := funext fun i => ZMod.natCast_zmod_val _
  have e := supported_expansion s hp F (fun i => (x i).val)
  rw [same] at e
  exact e

theorem evaluation_bits (s : Fin r → ℕ) (p : ℕ) (x : CyclicInputs s)
    (out : Vector (Vector (Word p) 1) (traversal s p).rows.length) :
    let D := maxCyclicDegree s p
    let L := width (largest s) D
    let K := (traversal s p).rows.length
    let A := 20*(p+1)^2
    (evaluation s p x out).steps ≤ r*D*(80*(L+1)^2)+K*(r*(p+L+1+A)+2*A) := by
  let D := maxCyclicDegree s p
  let L := width (largest s) D
  let K := (traversal s p).rows.length
  let A := 20*(p+1)^2
  let B := (words (p:=p) x).value
  have prep : (words (p:=p) x).steps≤r*(D*(80*(L+1)^2)) := by
    calc
      _ ≤ ∑ _ : Fin r, D*(80*(L+1)^2) := Finset.sum_le_sum (fun i _ => bank_bits L (x i).val D)
      _ = _ := by simp
  have term_ (j : Fin K) : (termValue L B (position (indices s p j)) out[j][0]).steps≤r*(p+L+1+A)+A := by
    change (foldWords .mul (·*·) 1 r _).steps+(code .mul p).length≤_
    exact Nat.add_le_add (fold_bits .mul _ _ r (p+L+1) _ (fun _ => le_rfl)) (fee .mul p)
  have tail := fold_bits .add (·+·) (0 : Word p) K _ (fun j => termValue L B (position (indices s p j)) out[j][0]) term_
  change (words (p:=p) x).steps+(foldWords .add (·+·) 0 K _).steps ≤ _
  apply (Nat.add_le_add prep tail).trans_eq
  dsimp only [A,K,D,L]
  ring

end Paper7.FinitePrecision.CyclicWork

#print axioms Paper7.FinitePrecision.CyclicWork.evaluate_program
#print axioms Paper7.FinitePrecision.CyclicWork.evaluation_bits

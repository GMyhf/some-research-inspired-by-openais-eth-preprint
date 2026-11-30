import Paper7.AtomicProcessingSamplePolynomial

/-! Construct the coefficient of a separating edge by an actual fixed-width
arithmetic circuit. This avoids storing the value of an unbounded power of a
signed source input. Its control data come from the signed coordinate table. -/
namespace Paper7.AtomicProcessing.Sample
open FinitePrecision TreeDescent HomogeneousCompilation ProductContraction BinaryPanel
open scoped BigOperators
variable {n r : ℕ}

def scan (raw : Fin n→Fin r→ℤ) (i j : Fin n) : List (Fin r) → (Option (Fin r) × ℕ)
  | [] => (none,0)
  | k::ks => if raw i k=raw j k then
      let t := scan raw i j ks
      (t.1,t.2+1)
    else (some k,1)

theorem scan_position (raw : Fin n→Fin r→ℤ) (i j : Fin n) (ks : List (Fin r)) :
    (scan raw i j ks).1=ks.find? (fun k=>decide (raw i k≠raw j k)) ∧ (scan raw i j ks).2≤ks.length := by
  induction ks with
  | nil => simp [scan]
  | cons k ks ih =>
    by_cases same : raw i k=raw j k
    · simp [scan,same,ih.1]; omega
    · simp [scan,same]

def halvings : ℕ→ℤ→ℕ
  | 0,_ => 0
  | b+1,z => if z%2=0 then halvings b (z/2)+1 else 1

theorem halving_cost (b : ℕ) (z : ℤ) : halvings b z≤b := by
  induction b generalizing z with
  | zero => simp [halvings]
  | succ b ih =>
    rw [halvings]
    split
    · exact Nat.succ_le_succ (ih _)
    · omega

def geomExpr : ℕ → Expr ℤ Unit
  | 0 => .atom (.inr 0)
  | H+1 => .binary .add (.atom (.inr 1)) (.binary .mul (.atom (.inl ())) (geomExpr H))

theorem geom_value (H : ℕ) (z : ℤ) : (geomExpr H).value (fun _ => z) = geometric z H := by
  induction H with
  | zero => rfl
  | succ H ih => simp [geomExpr,geometric,Expr.value,Wire.eval,Op.eval,ih]

theorem geom_cost (H : ℕ) : (geomExpr H).ops=2*H := by
  induction H with
  | zero => rfl
  | succ H ih => simp [geomExpr,Expr.ops,ih]; omega

def coeffCode (H t : ℕ) := (Expr.binary .mul (.atom (.inr ((2:ℤ)^t))) (geomExpr H)).compile

theorem coefficient_code (b H : ℕ) (z : ℤ) :
    (((coeffCode H (b-(splitOdd b z).1)).run (fun _ => 1-(splitOdd b z).2) () : ℤ) : Word H) =
      unitCoefficient b H z := by
  rw [coeffCode,Expr.compile_value]
  simp only [Expr.value,Wire.eval,Op.eval,Sum.elim_inr,id_eq,geom_value,
    Int.cast_mul,Int.cast_pow,Int.cast_ofNat,unitCoefficient]
  have hg := geometric_map (Int.castRingHom (Word H)) (1-(splitOdd b z).2) H
  simp only [Int.coe_castRingHom,Int.cast_sub,Int.cast_one] at hg
  rw [hg]

theorem coefficient_gates (H t : ℕ) :
    (IntegerCircuit.compile H (coeffCode H t)).gates≤2+(2*H+1)*gateBudget H := by
  apply (IntegerCircuit.cost _).trans_eq
  simp only [coeffCode,Expr.compile_ops,Expr.ops,geom_cost,Nat.zero_add]

def pairWork (raw : Fin n→Fin r→ℤ) (B H : ℕ) (i j : Fin n) : ℕ :=
  let a := scan raw i j (List.finRange r)
  a.2 + match a.1 with
  | none => 0
  | some k =>
    let z := raw i k-raw j k
    halvings (B+1) z + (IntegerCircuit.compile H (coeffCode H (B+1-(splitOdd (B+1) z).1))).gates

theorem pair_work (raw : Fin n→Fin r→ℤ) (B H : ℕ) (i j : Fin n) :
    pairWork raw B H i j ≤ r+(B+1)+(2+(2*H+1)*gateBudget H) := by
  obtain ⟨_,cap⟩ := scan_position raw i j (List.finRange r)
  rw [List.length_finRange] at cap
  unfold pairWork
  dsimp only
  cases h : (scan raw i j (List.finRange r)).1 with
  | none => simp only [Nat.add_zero]; omega
  | some k =>
    dsimp only
    have hh := halving_cost (B+1) (raw i k-raw j k)
    have hg := coefficient_gates H (B+1-(splitOdd (B+1) (raw i k-raw j k)).1)
    exact (Nat.add_le_add cap (Nat.add_le_add hh hg)).trans_eq (Nat.add_assoc ..).symm

theorem original_work (raw : Fin n→Fin r→ℤ) (B p : ℕ) (target : Fin n→Word p) :
    let H := loss n B+p
    (∑i : Fin n,∑j : Fin n,pairWork raw B H i j) +
      (IntegerCircuit.compile H (interpolate raw B p target).compile).gates ≤
      n*n*(r+(B+1)+(2+(2*H+1)*gateBudget H))+(2+n*(3*n+2)*gateBudget H) := by
  dsimp only
  have pairs := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin n) _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => pair_work raw B (loss n B+p) i j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,←Nat.mul_assoc] at pairs
  apply Nat.add_le_add pairs
  apply (IntegerCircuit.cost _).trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (arithmetic_cost raw B p target)) _

end Paper7.AtomicProcessing.Sample

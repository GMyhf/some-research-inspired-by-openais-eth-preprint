import Paper7.UniversalCodec
import Paper7.HamiltonianReachCircuit

namespace Paper7.UniversalRow

open BooleanExpressions HamiltonianReachCircuit UniversalCodec
open scoped BigOperators

def codes (s n : ℕ) : List (Code s n) :=
  [.inl false,.inl true]++(List.finRange s).map (fun i => .inr (.inl i))++
    (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => .inr (.inr (i,j))))

theorem mem_codes {s n : ℕ} (g : Code s n) : g∈codes s n := by
  rcases g with b | (i | ⟨i,j⟩)
  · cases b <;> simp [codes]
  · simp [codes]
  · simp [codes]

theorem codes_length (s n : ℕ) : (codes s n).length=2+s+n^2 := by
  simp [codes,List.length_flatMap,pow_two]
  omega

def test {I : Type} (q : ℕ) (ids : Fin q → I) (d : Fin q → Bool) : Expr I :=
  all (List.ofFn (fun j => if d j then .input (ids j) else .not (.input (ids j))))

theorem test_value {I : Type} (q : ℕ) (ids : Fin q → I) (d : Fin q → Bool) (x : I → Bool) :
    (test q ids d).eval x=true ↔ d=(fun j => x (ids j)) := by
  rw [test,all_eval]
  simp only [List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff]
  constructor
  · intro h
    funext j
    have hh := h j
    cases hd : d j <;> cases hx : x (ids j) <;> simp_all [Expr.eval]
  · intro h j
    have hh := congrFun h j
    cases hd : d j <;> cases hx : x (ids j) <;> simp_all [Expr.eval]

theorem map_sum_le {A : Type} (xs : List A) (f : A → ℕ) (b : ℕ)
    (h : ∀ x∈xs,f x≤b) : (xs.map f).sum≤xs.length*b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have hh := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    simpa only [Nat.add_mul,Nat.one_mul,Nat.add_comm] using Nat.add_le_add ha hh

theorem test_cost {I : Type} (q : ℕ) (ids : Fin q → I) (d : Fin q → Bool) :
    (test q ids d).charge≤4*q+1 := by
  rw [test,all_charge,List.length_ofFn]
  have hh := map_sum_le (List.ofFn (fun j => if d j then (Expr.input (ids j)) else .not (.input (ids j))))
    Expr.charge 2 (by intro e he; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he; split_ifs <;> simp [Expr.charge])
  rw [List.length_ofFn] at hh
  omega

abbrev Input (s n : ℕ) := Fin (width s) ⊕ (Fin s ⊕ Fin n)

def gateExpr {s n : ℕ} : Code s n → Expr (Input s n)
  | .inl b => .constant b
  | .inr (.inl i) => .input (.inr (.inl i))
  | .inr (.inr (i,j)) => .not (.and (.input (.inr (.inr i))) (.input (.inr (.inr j))))

theorem gate_value {s n : ℕ} (g : Code s n) (d : Fin (width s) → Bool)
    (x : Fin s → Bool) (v : Fin n → Bool) :
    (gateExpr g).eval (Sum.elim d (Sum.elim x v))=(gate g).interpret x v := by
  rcases g with b | (i | ⟨i,j⟩) <;> rfl

theorem gate_cost {s n : ℕ} (g : Code s n) : (gateExpr g).charge≤5 := by
  rcases g with b | (i | ⟨i,j⟩) <;> simp [gateExpr,Expr.charge]

def valid (s n : ℕ) : Expr (Input s n) :=
  anyExpr ((codes s n).map (fun g => test (width s) Sum.inl (bits g)))

def output (s n : ℕ) : Expr (Input s n) :=
  anyExpr ((codes s n).map (fun g => .and (test (width s) Sum.inl (bits g)) (gateExpr g)))

theorem valid_value {s n : ℕ} (d : Fin (width s) → Bool) (x : Fin s → Bool) (v : Fin n → Bool) :
    (valid s n).eval (Sum.elim d (Sum.elim x v))=true ↔ ∃ g : Code s n,bits g=d := by
  rw [valid,anyExpr_eval]
  constructor
  · rintro ⟨e,he,hv⟩
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp he
    exact ⟨g,(test_value (width s) (Sum.inl : Fin (width s) → Input s n) (bits g)
      (Sum.elim d (Sum.elim x v))).mp hv⟩
  · rintro ⟨g,hg⟩
    exact ⟨_,List.mem_map.mpr ⟨g,mem_codes g,rfl⟩,(test_value _ _ _ _).mpr hg⟩

theorem output_value {s n : ℕ} (d : Fin (width s) → Bool) (x : Fin s → Bool) (v : Fin n → Bool) :
    (output s n).eval (Sum.elim d (Sum.elim x v))=true ↔
      ∃ g : Code s n,bits g=d ∧ (gate g).interpret x v=true := by
  rw [output,anyExpr_eval]
  constructor
  · rintro ⟨e,he,hv⟩
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp he
    rw [Expr.eval,Bool.and_eq_true,test_value,gate_value] at hv
    exact ⟨g,hv⟩
  · rintro ⟨g,hd,hg⟩
    refine ⟨_,List.mem_map.mpr ⟨g,mem_codes g,rfl⟩,?_⟩
    rw [Expr.eval,Bool.and_eq_true,test_value,gate_value]
    exact ⟨hd,hg⟩

theorem encoded {s n : ℕ} (hn : n≤s) (g : Code s n) (x : Fin s → Bool) (v : Fin n → Bool) :
    (valid s n).eval (Sum.elim (bits g) (Sum.elim x v))=true ∧
    (output s n).eval (Sum.elim (bits g) (Sum.elim x v))=(gate g).interpret x v := by
  refine ⟨(valid_value _ _ _).mpr ⟨g,rfl⟩,?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [output_value]
  constructor
  · rintro ⟨h,he,hv⟩
    have hh := bits_injective hn he
    subst h
    exact hv
  · intro h
    exact ⟨g,rfl,h⟩

theorem valid_cost (s n : ℕ) : (valid s n).charge≤(2+s+n^2)*(4*width s+4)+1 := by
  rw [valid,anyExpr_charge,List.length_map,List.map_map]
  have hh := map_sum_le (codes s n) (fun g => (test (width s) Sum.inl (bits g) : Expr (Input s n)).charge)
    (4*width s+1) (fun g _ => test_cost _ _ _)
  rw [codes_length] at hh ⊢
  calc
    _≤(2+s+n^2)*(4*width s+1)+3*(2+s+n^2)+1 := Nat.add_le_add_right (Nat.add_le_add_right hh _) _
    _=_ := by simp only [Nat.mul_add,Nat.mul_one,Nat.mul_comm]; omega

theorem output_cost (s n : ℕ) : (output s n).charge≤(2+s+n^2)*(4*width s+11)+1 := by
  rw [output,anyExpr_charge,List.length_map,List.map_map]
  have hh := map_sum_le (codes s n)
    (fun g => (Expr.and (test (width s) Sum.inl (bits g)) (gateExpr g)).charge)
    (4*width s+8) (by
      intro g _
      have ht := test_cost (width s) (Sum.inl : Fin (width s) → Input s n) (bits g)
      have hg := gate_cost g
      simp only [Expr.charge]
      omega)
  rw [codes_length] at hh ⊢
  calc
    _≤(2+s+n^2)*(4*width s+8)+3*(2+s+n^2)+1 := Nat.add_le_add_right (Nat.add_le_add_right hh _) _
    _=_ := by simp only [Nat.mul_add,Nat.mul_comm]; omega

#print axioms encoded
#print axioms output_value
#print axioms valid_cost
#print axioms output_cost

end Paper7.UniversalRow

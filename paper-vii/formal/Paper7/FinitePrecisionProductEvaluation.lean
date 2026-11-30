import Paper7.FinitePrecisionMarginalCircuit
import Paper7.FinitePrecisionProductFold

/-! The one-layer and single-terminal numerical algorithms use the actual
shared table-acquisition circuit. Raw representative ingestion and the
public-zero output suffix have their own word maps. -/

namespace Paper7.ProductContraction

open FinitePrecision TreeDescent FiniteArithmetic
open scoped BigOperators

variable {R S : Type*} [CommRing R] [CommRing S]

theorem geometric_map (φ : R→+*S) (z : R) (r : ℕ) :
    φ (geometric z r)=geometric (φ z) r := by
  induction r with
  | zero => exact φ.map_zero
  | succ r ih => simp [geometric,ih]

private theorem word_rep (r : ℕ) (z : ℤ) : ((z : Word r).val : ℤ)≡z [ZMOD (2:ℤ)^r] := by
  have h := (ZMod.intCast_eq_intCast_iff ((z : Word r).val : ℤ) z (2^r)).mp
    (by simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val (z : Word r))
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

def normalizeWord (b B r : ℕ) (h : b≤B) (x : Word (B+r)) : Word r :=
  publicShift r b (narrow (Nat.add_le_add_right h r) x)

theorem normalize_multiple (b B r : ℕ) (h : b≤B) (x : ℤ) :
    let raw := ((2:ℤ)^b*x : ℤ)
    let z := narrow (Nat.add_le_add_right h r) (raw : Word (B+r))
    2^b∣z.val ∧ normalizeWord b B r h raw=(x : Word r) := by
  dsimp only
  unfold normalizeWord
  rw [map_intCast]
  exact (wordShift_iff _ _ _ _).mpr (word_rep _ _)

theorem normalized_lift_independent (b B r : ℕ) (h : b≤B) (x y : ℤ)
    (he : (((2:ℤ)^b*x : ℤ) : Word (B+r))=(((2:ℤ)^b*y : ℤ) : Word (B+r))) :
    (x : Word r)=(y : Word r) := by
  rw [←(normalize_multiple b B r h x).2,←(normalize_multiple b B r h y).2,he]

def appendZeros (B r : ℕ) (x : Word r) : Word (B+r) := ((2:ℤ)^B*(x.val:ℤ) : ℤ)

theorem appendZeros_cast (B r : ℕ) (x : ℤ) :
    appendZeros B r (x : Word r)=(((2:ℤ)^B*x : ℤ) : Word (B+r)) := by
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
  change _≡_ [ZMOD ((2^(B+r) : ℕ):ℤ)]
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_add,Int.modEq_iff_dvd]
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp (word_rep r x)
  exact ⟨z,by linear_combination ((2:ℤ)^B)*hz⟩

variable {E L U A : Type} [Fintype E] [Fintype L] [Fintype U] [Fintype A]
  [DecidableEq E] [DecidableEq L] [DecidableEq U] [DecidableEq A]

def pairCost (l : E→L) (u : E→U) (A : Type) [Fintype A] :=
  sideWork l A+sideWork u A+(2*Fintype.card A+3)*Fintype.card E+1

noncomputable def lateCircuit (l : E→L) (u : E→U) (a r : ℕ) : Circuit ℤ (RawPair l u A) Unit :=
  .seq (pairCircuit l u) (lateConsumer ((2:ℤ)^a) r)

noncomputable def directCircuit (l : E→L) (u : E→U) (r : ℕ) : Circuit (Word r) (RawPair l u A) Unit :=
  .seq (pairCircuit l u) (unitConsumer (Word r) r)

theorem producer_costs (l : E→L) (u : E→U) (a r : ℕ)
    (hl : ∀v,0<Fintype.card (Ports l v)) (hu : ∀v,0<Fintype.card (Ports u v)) :
    (lateCircuit (A:=A) l u a r).gates≤pairCost l u A+14+6*r ∧
    (directCircuit (A:=A) l u r).gates≤pairCost l u A+12+10*r.size := by
  simp only [lateCircuit,directCircuit,Circuit.gates,pairCircuit_cost l u hl hu]
  have h1 := lateConsumer_cost ((2:ℤ)^a) r
  have h2 := unitConsumer_cost (R := Word r) r
  dsimp only [pairCost]
  omega

theorem lateCircuit_integer (l : E→L) (u : E→U) (a r : ℕ) (X : Tables l A ℤ) (Y : Tables u A ℤ) :
    evaluate (lateCircuit l u a r) (rawValue l u X Y) ()=
      numerator l u X Y*(blend ((2:ℤ)^a) (denominator l u X Y) r).1 := by
  change evaluate (lateConsumer ((2:ℤ)^a) r) (evaluate (pairCircuit l u) (rawValue l u X Y)) ()=_
  rw [pairCircuit_correct,evaluate_eq_evalMap,lateConsumer_values]
  rfl

/-- All raw entries are ingested once at width P and the sole nonunit
gate reads the scalar output of this circuit at exactly that width. -/
theorem lateCircuit_word (l : E→L) (u : E→U) (b r : ℕ)
    (hl : ∀v,0<Fintype.card (Ports l v)) (hu : ∀v,0<Fintype.card (Ports u v))
    (T : Tables l A ℤ) (W : Tables u A ℤ)
    (hT : ∀v,ProductTable (mapTables l (Int.castRingHom (Word r)) T v))
    (hW : ∀v,ProductTable (mapTables u (Int.castRingHom (Word r)) W v))
    (oT : ∀v,Odd (total (T v))) (oW : ∀v,Odd (total (W v))) :
    let D := Fintype.card L+Fintype.card U
    let a := b*(2*Fintype.card E-D)
    let p := b*D+r
    let P := a*r+p
    let X := scaleTables l ((2:ℤ)^b) T
    let Y := scaleTables u ((2:ℤ)^b) W
    let f := Int.castRingHom (Word P)
    let Q := circuitMap f (lateCircuit l u a r)
    let n := evaluate Q (f ∘ rawValue l u X Y) ()
    Q.gates≤pairCost l u A+14+6*r ∧ 2^(a*r)∣n.val ∧
      publicShift p (a*r) n=((partition l u X Y : ℤ) : Word p) := by
  dsimp only
  constructor
  · rw [circuitMap_cost];exact (producer_costs l u _ r hl hu).1
  · rw [circuit_naturality,lateCircuit_integer]
    exact late_word_contraction l u b r hl hu T W hT hW oT oW

theorem directCircuit_word (l : E→L) (u : E→U) (b r : ℕ)
    (hl : ∀v,0<Fintype.card (Ports l v)) (hu : ∀v,0<Fintype.card (Ports u v))
    (hne : 1≤Fintype.card L+Fintype.card U) (T : Tables l A ℤ) (W : Tables u A ℤ)
    (hT : ∀v,ProductTable (mapTables l (Int.castRingHom (Word r)) T v))
    (hW : ∀v,ProductTable (mapTables u (Int.castRingHom (Word r)) W v))
    (oT : ∀v,Odd (total (T v))) (oW : ∀v,Odd (total (W v))) :
    let D := Fintype.card L+Fintype.card U
    let B := b*D
    let X := scaleTables l ((2:ℤ)^b) T
    let Y := scaleTables u ((2:ℤ)^b) W
    let hb := Nat.le_mul_of_pos_right b hne
    let raw := (Int.castRingHom (Word (B+r))) ∘ rawValue l u X Y
    let Q := directCircuit (A:=A) l u r
    (∀i,2^b∣(narrow (Nat.add_le_add_right hb r) (raw i)).val) ∧
      Q.gates≤pairCost l u A+12+10*r.size ∧
      appendZeros B r (evaluate Q (normalizeWord b B r hb ∘ raw) ())=
        ((partition l u X Y : ℤ) : Word (B+r)) := by
  let D := Fintype.card L+Fintype.card U
  let B := b*D
  have hb : b≤B := Nat.le_mul_of_pos_right b hne
  let q := Int.castRingHom (Word r)
  let T' := mapTables l q T
  let W' := mapTables u q W
  let X := scaleTables l ((2:ℤ)^b) T
  let Y := scaleTables u ((2:ℤ)^b) W
  let raw := (Int.castRingHom (Word (B+r))) ∘ rawValue l u X Y
  have hx (i : RawPair l u A) : raw i=(((2:ℤ)^b*rawValue l u T W i : ℤ):Word (B+r)) := by
    cases i <;> rfl
  constructor
  · intro i
    change 2^b∣(narrow _ (raw i)).val
    rw [hx]
    exact (normalize_multiple b B r hb _).1
  refine ⟨(producer_costs l u 0 r hl hu).2,?_⟩
  have hIn : normalizeWord b B r hb ∘ raw=rawValue l u T' W' := by
    funext i
    change normalizeWord b B r hb (raw i)=_
    rw [hx,(normalize_multiple b B r hb _).2]
    cases i <;> rfl
  have hid := marginal_contraction l u T' W' hT hW hl hu
  let s := denominator l u T W
  have hodd := odd_denominator l u T W oT oW
  have hi : (q s)*geometric (1-q s) r=1 := by
    have h0 := (ZMod.intCast_eq_intCast_iff (s*geometric (1-s) r) 1 (2^r)).mpr (by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using inverse_at_precision s hodd r)
    change q (s*geometric (1-s) r)=q 1 at h0
    simpa only [map_mul,geometric_map,map_sub,map_one] using h0
  change appendZeros B r (evaluate (unitConsumer (Word r) r)
    (evaluate (pairCircuit l u) (normalizeWord b B r hb ∘ raw)) ())=_
  rw [hIn,pairCircuit_correct,evaluate_eq_evalMap,unitConsumer_values]
  change appendZeros B r (numerator l u T' W'*geometric (1-denominator l u T' W') r)=_
  have hd : denominator l u T' W'=q s := (map_denominator l u q T W).symm
  have hv : numerator l u T' W'*geometric (1-denominator l u T' W') r=q (partition l u T W) := by
    rw [hid,hd,mul_right_comm,hi,one_mul,map_partition]
  rw [hv]
  change appendZeros B r ((partition l u T W : ℤ):Word r)=((partition l u X Y : ℤ):Word (B+r))
  rw [appendZeros_cast,partition_scale,←pow_mul]

#print axioms producer_costs
#print axioms lateCircuit_word
#print axioms directCircuit_word
#print axioms normalized_lift_independent

end Paper7.ProductContraction

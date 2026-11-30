import Paper7.AlgebraPermissionJointPrice
import Paper7.AlgebraPermissionModularWord

/-! Exact field joint-state blocks, true modular accumulating words and
other already separated blocks in the same rational affine terminal. -/

namespace Paper7.PermissionMixedBlocks

open Finset CopyCuts PermissionJointPrice
open scoped BigOperators Classical

variable {N K : ℕ} {Q : Type} (C : Q → Port N K → Bool)

structure Modular (C : Q → Port N K → Bool) where
  cut : Q
  width : ℕ
  wordPred : ℕ
  precisionPred : ℕ
  left : Side C cut true → Fin width → ℤ
  right : Side C cut false → Fin width → ℤ
  decode : ZMod (2^(wordPred+1)) → ZMod (2^(precisionPred+1))
  scale : ℚ
  representative : (Port N K → Bool) → ℤ

variable {C} (b : Modular C)

abbrev MIdx := PermissionModularWord.Index b.width b.wordPred (b.precisionPred+1)

def aggregate (x : Port N K → Bool) : ZMod (2^(b.wordPred+1)) :=
  ∑ i, (b.left (fun p => x p.val) i : ZMod _) * (b.right (fun p => x p.val) i : ZMod _)

noncomputable def sumInt (x : Port N K → Bool) : ℤ := ∑ i : MIdx b,
  PermissionModularWord.sender b.wordPred (b.precisionPred+1) b.left i (fun p => x p.val) *
  PermissionModularWord.receiver b.wordPred (b.precisionPred+1) b.decode b.right i (fun p => x p.val)

theorem mod_correct (x : Port N K → Bool) : (sumInt b x : ZMod (2^(b.precisionPred+1))) =
    b.decode (aggregate b x) := PermissionModularWord.separated _ _ _ _ _ (Nat.succ_pos _) _ _

noncomputable def modTerm (i : MIdx b) : Term C ℚ where
  atCut := b.cut
  scale := b.scale
  yes x := PermissionModularWord.sender b.wordPred (b.precisionPred+1) b.left i x
  no y := PermissionModularWord.receiver b.wordPred (b.precisionPred+1) b.decode b.right i y

theorem mod_expansion (x : Port N K → Bool) :
    (∑ i : MIdx b, work C (modTerm b i) x) = b.scale * (sumInt b x : ℚ) := by
  simp only [work,modTerm,sumInt,Int.cast_sum,Int.cast_mul,mul_sum,mul_assoc]

theorem safe_error (words : ∀ x, (b.representative x : ZMod (2^(b.precisionPred+1))) =
      b.decode (aggregate b x))
    (safe : ∃ e : ℤ, b.scale * (2:ℚ)^(b.precisionPred+1) = 2*e) (x : Port N K → Bool) :
    ∃ e : ℤ, b.scale * (sumInt b x : ℚ) = b.scale * b.representative x + 2*e := by
  have z : ((sumInt b x - b.representative x : ℤ) : ZMod (2^(b.precisionPred+1))) = 0 := by
    rw [Int.cast_sub,mod_correct,words,sub_self]
  obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z
  obtain ⟨d,hd⟩ := safe
  refine ⟨d*m,?_⟩
  have h : (sumInt b x : ℚ) - b.representative x = (2:ℚ)^(b.precisionPred+1)*m := by exact_mod_cast hm
  rw [Int.cast_mul]
  linear_combination b.scale*h+(↑m : ℚ)*hd

structure Products (C : Q → Port N K → Bool) where
  cut : Q
  count : ℕ
  coeff : Fin count → ℚ
  left : Fin count → Side C cut true → ℚ
  right : Fin count → Side C cut false → ℚ

inductive Item (C : Q → Port N K → Bool)
  | finite (b : Block C ℚ)
  | word (b : Modular C)
  | products (b : Products C)
  | constant (q : Q) (c : ℚ)

namespace Item

def cut : Item C → Q
  | .finite a => a.cut | .word a => a.cut | .products a => a.cut | .constant q _ => q

noncomputable def capacity : Item C → ℕ
  | .finite a => cap a
  | .word a => let D := PermissionModularWord.cutoff a.wordPred (a.precisionPred+1)
               (a.width+D).choose D
  | .products a => a.count | .constant _ _ => 1

noncomputable def Index : Item C → Type
  | .finite a => (poly a).support | .word a => MIdx a | .products a => Fin a.count | .constant _ _ => PUnit

noncomputable instance finiteIndex (t : Item C) : Fintype t.Index := by
  cases t <;> simp only [Index] <;> infer_instance

theorem size (t : Item C) : Fintype.card t.Index ≤ t.capacity := by
  cases t with
  | finite a => simpa only [Index,capacity,Fintype.card_coe] using PermissionJointPrice.size a
  | word a => exact PermissionModularWord.size .. 
  | products a => simp [Index,capacity]
  | constant q c => simp [Index,capacity]

noncomputable def terms : (t : Item C) → t.Index → Term C ℚ
  | .finite a, i => term a i
  | .word a, i => modTerm a i
  | .products a, i => ⟨a.cut,a.coeff i,a.left i,a.right i⟩
  | .constant q c, _ => ⟨q,c,fun _=>1,fun _=>1⟩

theorem atCut (t : Item C) (i : t.Index) : (t.terms i).atCut = t.cut := by cases t <;> rfl

noncomputable def raw (t : Item C) (x : Port N K → Bool) := ∑ i : t.Index, work C (t.terms i) x

noncomputable def actual (t : Item C) (x : Port N K → Bool) : ℚ :=
  match t with
  | .finite a => value a x | .word a => a.scale * (a.representative x : ℚ)
  | .products a => ∑ i, a.coeff i * a.left i (fun p => x p.val) * a.right i (fun p => x p.val)
  | .constant _ c => c

def valid : Item C → Prop
  | .word a => (∀ x, (a.representative x : ZMod (2^(a.precisionPred+1))) = a.decode (aggregate a x)) ∧
      ∃ d : ℤ, a.scale * (2:ℚ)^(a.precisionPred+1) = 2*d
  | _ => True

theorem correction (t : Item C) (ok : t.valid) (x : Port N K → Bool) :
    ∃ e : ℤ, t.raw x = t.actual x + 2*e := by
  cases t with
  | finite a => exact ⟨0,by simpa [raw,Index,terms,actual] using expansion a x⟩
  | word a =>
    obtain ⟨e,h⟩ := safe_error a ok.1 ok.2 x
    exact ⟨e,(mod_expansion a x).trans h⟩
  | products a => exact ⟨0,by simp [raw,Index,terms,actual,work]⟩
  | constant q c => exact ⟨0,by simp [raw,Index,terms,actual,work]⟩

end Item

#print axioms mod_correct
#print axioms mod_expansion
#print axioms safe_error
#print axioms Item.correction

end Paper7.PermissionMixedBlocks

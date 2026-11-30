import Paper7.CircuitOracleCompactCount
import Paper7.CircuitOracleCountScheme
import Paper7.CircuitEncodingSolve

/-! Decode a real oracle circuit file, densely renumber its original
coordinates, ask the count-bit addresses, and write the actual unused
zero suffix of a positive count in the original declared width. -/

namespace Paper7.CircuitLanguages.Relativized.CircuitScheme
open Gates Gates.Coordinates
open scoped BigOperators

theorem sum_card (i : Item) (A : Word→Bool) :
    ((allInputs i).map (fun a => (i.circuit.value A ((ExposedDigit.bitWord i.w).symm a)).toNat)).sum=
      Nat.card (Accept i.circuit A) := by
  classical
  simp only [allInputs,List.finRange,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  have perm := (ExposedDigit.bitWord i.w).symm.sum_comp (fun y => (i.circuit.value A y).toNat)
  apply perm.trans
  apply Finset.sum_congr rfl
  intro y _
  cases h : i.circuit.value A y <;> simp

theorem original (e : ℕ→ℕ) (r : Raw→Bool) (i : Item) (normalized : i.w≤(File.write i.circuit).length) :
    let A := (scheme e).oracle r
    A (derived (pad e) i.word)=Payload.select i.digit (Nat.card (Accept i.circuit A)) :=
  (source e r i normalized).trans (congrArg (Payload.select i.digit) (sum_card ..))

def ask (e : ℕ→ℕ) (A : Word→Bool) (c : Circuit w) (d : Option ℕ) :=
  A (derived (pad e) (Item.word ⟨w,c,d⟩))

def compactNum (e : ℕ→ℕ) (A : Word→Bool) (c : Circuit w) :=
  (WordSimulation.bitWord (fun j : Fin (w+1) => ask e A c (some j.val))).toNat

theorem number_correct (e : ℕ→ℕ) (r : Raw→Bool) (c : Circuit w) (normalized : w≤(File.write c).length) :
    compactNum e ((scheme e).oracle r) c=Nat.card (Accept c ((scheme e).oracle r)) := by
  let A := (scheme e).oracle r
  let N := Nat.card (Accept c A)
  have bound : N≤2^w := by
    classical
    exact (Nat.card_le_card_of_injective (Subtype.val : Accept c A→(Fin w→Bool)) Subtype.val_injective).trans_eq
      (by simp)
  have fit : N<2^(w+1) := bound.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  let v := BitVec.ofNatLT N fit
  have f : (fun j : Fin (w+1) => ask e A c (some j.val))=WordSimulation.bits v := by
    funext j
    exact original e r ⟨w,c,some j.val⟩ normalized
  change (WordSimulation.bitWord _).toNat=N
  rw [f,WordSimulation.bitWord_bits]
  rfl

def solve (e : ℕ→ℕ) (A : Word→Bool) (s : Word) : Option Bool := do
  let p ← File.read s
  return ask e A (compact p.2) none

def countFile (e : ℕ→ℕ) (A : Word→Bool) (s : Word) : Option Word := do
  let p ← File.read s
  let n := compactNum e A (compact p.2)
  return CircuitEncoding.Code.output n (p.1-(dict p.2).length)

theorem complete (e : ℕ→ℕ) (r : Raw→Bool) (c : Circuit w) :
    let A := (scheme e).oracle r
    (solve e A (File.write c)=some true↔∃x,c.value A x=true) ∧
    ∃s,countFile e A (File.write c)=some s ∧ CircuitEncoding.Code.value s=Nat.card (Accept c A) ∧
      s.length=(if Nat.card (Accept (compact c) A)=0 then 1 else (Nat.card (Accept (compact c) A)).log2+1+(w-(dict c).length)) := by
  classical
  let A := (scheme e).oracle r
  let C := compact c
  let d := w-(dict c).length
  let nc := Nat.card (Accept C A)
  have bits : compactNum e A C=nc := number_correct _ _ _ (normalized c)
  have one : ask e A C none=Payload.select none nc := original e r ⟨_,C,none⟩ (normalized c)
  dsimp only
  constructor
  · rw [solve,File.read_exact]
    change (some (ask e A C none)=some true ↔ _)
    rw [one,Option.some.injEq]
    simp only [Payload.select,bne_iff_ne,←Nat.pos_iff_ne_zero]
    rw [satisfiable c A]
    change 0<Nat.card (Accept C A) ↔ _
    rw [Nat.card_pos_iff]
    constructor
    · rintro ⟨⟨x,h⟩,_⟩; exact ⟨x,h⟩
    · rintro ⟨x,h⟩; exact ⟨⟨⟨x,h⟩⟩,inferInstance⟩
  · refine ⟨CircuitEncoding.Code.output nc d,?_,?_,(CircuitEncoding.Code.output_exact ..).2⟩
    · rw [countFile,File.read_exact]
      change some (CircuitEncoding.Code.output (compactNum e A C) d)=_
      rw [bits]
    · exact (CircuitEncoding.Code.output_exact ..).1.trans (exact_count c A).symm

end Paper7.CircuitLanguages.Relativized.CircuitScheme
#print axioms Paper7.CircuitLanguages.Relativized.CircuitScheme.complete

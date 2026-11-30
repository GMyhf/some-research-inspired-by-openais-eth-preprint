import FixedChargedD1
import FixedNativeExactOutput
import MeasuredCallback

noncomputable section
namespace SharpETH.Fixed.ConcreteNative
open Paper7 NativeDfsActive NativeDfsActive.History
open Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Concrete Incidence NativeIncidence
open scoped Classical

/-- Three-stage exact same-run theorem. The two file computations named
in the premises are precisely the remaining source-preparation obligations. -/
theorem prepared_to_exact_uniform {α : Type} (src : α→Word)
    (n : α→ℕ) (F : (i : α)→Formula (Fin (n i)))
    (cs : (i : α)→List (F i)) (hd : ∀ i, (cs i).Nodup)
    (hc : ∀ i (C : F i), C∈cs i) (hn : ∀ i, 0<n i)
    (k : ℕ) (hk : ∀ i (C : F i), C.val.card ≤ k)
    (unused : Computes src (fun i => tally (unusedCount (F i)))) :
    let q := fun i => input (cs i) (hd i) (hc i) (hn i)
    let kind := fun i => emittedKind (cs i)
    let s := fun i => NativeCallbackBank.nativeShape (q i) (kind i) (max k 3)
      (concrete_arity_guard (cs i) (hd i) (hc i) (hn i) k (hk i))
    let desc := fun i => NativeCallbackBank.descriptor (s i) (n i)
    let g := fun i => countingJob (q i) (desc i) (kind i)
    Computes src (fun i => (g i).source) →
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C b K : ℕ,
      ∀ i (density : ℝ) (_hdensity : 0 ≤ density)
        (_hs : ((F i).card : ℝ) ≤ density * (n i)),
        let N := (src i).length+n i+(cs i).length+1
        let P := C*(N+1)^b
        ∃ t : ℕ, (t : ℝ) ≤ (P : ℝ) * (2 : ℝ)^
          ((K : ℝ)*(8*(4*(k : ℝ)*density+1)+3)*CircuitBlocks.SparseCSP.rate (n i) (max 1 (k : ℝ))) ∧
          FileCall.Returns Z o (Fields.word (src i)) (Fields.word (SharpETH.Output.countWord (sourceCount (F i)))) t P := by
  intro q kind s desc g pre
  obtain ⟨M,m,A,a,K,run⟩ := normalized_charged_run k
  let result := fun i => (g i).job.answer
  let packed := fun i => pair (result i) (src i)
  have absent : Computes packed (fun i => tally (unusedCount (F i))) :=
    (copy packed).second.computes.then_ unused
  have zeros : Computes packed (fun i => List.replicate (unusedCount (F i)) false) := by
    apply (absent.then_ (substitute _ (fun _ => [false])).computes).congr
    intro i
    rw [← List.map_eq_flatMap,List.map_const']
    simp [tally]
  have word_ : Computes packed result := (copy packed).first.computes
  let shifted := fun i => List.replicate (unusedCount (F i)) false ++ result i
  have suff : Computes packed shifted := zeros.append word_
  have trim := (SharpETH.PortTrim.CP74.canonical_count_printer.reindex shifted).computes
  have post : Computes packed (fun i => SharpETH.Output.countWord (sourceCount (F i))) := by
    apply (suff.then_ trim).congr
    intro i
    simp only [Function.comp_apply,shifted,SharpETH.Output.prepend_zero_value]
    rw [native_value_with_unused (cs i) (hd i) (hc i) (hn i) (desc i)]
  obtain ⟨Z,o,B,b,go⟩ := SharpETH.Ordinary.measured_callback pre post M m
  let p := fun (r : ℕ) => A*(r+1)^a
  let q_ := fun (r : ℕ) => B*(r+1)^b
  obtain ⟨C,d,cover⟩ : PolyBound (fun r => p r+q_ r) := by
    dsimp only [p,q_]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  refine ⟨Z,o,C,d,K,?_⟩
  intro i density hdensity hs
  dsimp only
  let N := (src i).length+n i+(cs i).length+1
  let base := n i+(cs i).length+1
  let P := p base
  let Q := B*((src i).length+(result i).length+1)^b
  let E := (K : ℝ)*(8*(4*(k : ℝ)*density+1)+3)*CircuitBlocks.SparseCSP.rate (n i) (max 1 (k : ℝ))
  have llen : (result i).length = n i+1 := by
    rw [show result i = NativeBinary.encode (n i+1) ((g i).job.arr 0 0)
      from (actual_D1_count_word (cs i) (hd i) (hc i) (hn i) (desc i)).2.1]
    simp [NativeBinary.encode, BitStream.low_length]
  have pb : P ≤ p N := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [N,base];omega) _)
  have qb : Q ≤ q_ N := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [llen];dsimp [N];omega) _)
  have sum : Q+P ≤ C*(N+1)^d := by
    have h : p N+q_ N ≤ C*(N+1)^d := cover N
    omega
  obtain ⟨t,ht,ok⟩ := run (cs i) (hd i) (hc i) (hn i) (hk i) density hdensity hs
  obtain ⟨v,hv,done⟩ := go i t P ok
  have one : 1 ≤ (2 : ℝ)^E := by
    apply Real.one_le_rpow (by norm_num)
    dsimp [E,CircuitBlocks.SparseCSP.rate]
    positivity
  refine ⟨v,?_,space_mono done sum⟩
  have hv' : (v : ℝ) ≤ (Q : ℝ)+t := by exact_mod_cast hv
  calc
    (v : ℝ) ≤ (Q : ℝ)+t := hv'
    _ ≤ (Q : ℝ)*(2 : ℝ)^E + (P : ℝ)*(2 : ℝ)^E :=
      add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) one) ht
    _ = ((Q+P : ℕ) : ℝ)*(2 : ℝ)^E := by push_cast;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast sum) (by positivity)

#print axioms prepared_to_exact_uniform
end SharpETH.Fixed.ConcreteNative

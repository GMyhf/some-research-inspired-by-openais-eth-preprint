import CanonicalContextStep
import CanonicalSerialMap
namespace SharpUpper.Canonical.Loop
open Paper7.NativeDfsControl.Files
open Paper7.ReductionLanguages

theorem computes_context_map {α : Type} (a₀ : α) (enc : α → Word) (v : Word → α → Word)
    (value : Computes (fun a : Word × α => pair a.1 (enc a.2)) (fun a => v a.1 a.2)) :
    Computes (fun a : Word × List α => pair a.1 (encodeList enc a.2))
      (fun a => serial (a.2.map (v a.1))) := by
  obtain ⟨A,d,vsize⟩ := value.size_bound
  let n := fun a : Word × List α => a.2.length+1
  let tr := fun (a : Word × List α) (i : Nat) =>
    contextState enc a.1 (a.2.drop i) (serial ((a.2.take i).map (v a.1)))
  have step :
      Computes (fun p : Σ a, Fin (n a) => false::tr p.1 p.2.val)
        (fun p => decide (p.2.val+1=n p.1)::tr p.1 (p.2.val+1)) := by
    let f := fun p : Σ a, Fin (n a) =>
      (p.1.1,p.1.2.drop p.2.val,serial ((p.1.2.take p.2.val).map (v p.1.1)))
    apply ((contextual_step a₀ enc v value).reindex f).congr
    intro ⟨⟨ctx,l⟩,j⟩
    change (l.drop j.val).isEmpty :: contextState enc ctx (advance (v ctx) (f ⟨(ctx,l),j⟩).2).1
      (advance (v ctx) (f ⟨(ctx,l),j⟩).2).2 = _
    rw [show advance (v ctx) (f ⟨(ctx,l),j⟩).2 =
      (l.drop (j.val+1), serial ((l.take (j.val+1)).map (v ctx)))
      from advance_cut (v ctx) l j.val]
    congr 1
    have p : (l.drop j.val).isEmpty = true ↔ j.val+1=n (ctx,l) := by
      rw [List.isEmpty_iff,List.drop_eq_nil_iff]
      have lt := j.isLt
      dsimp [n] at *
      omega
    cases h : (l.drop j.val).isEmpty <;> simp_all
  have bnd : PolyBound (fun s => 4*s+2+(s+1)*(2*(A*(s+1)^d)+1)+(s+1)) := by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant |
      apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨B,e,hB⟩ := bnd
  have base_cap (a : Word × List α) : 2*a.1.length+1+(encodeList enc a.2).length ≤ (tr a 0).length := by
    simp [tr,contextState,stateWord,pair_length,serial]
    omega
  have loop := computes_trajectory n tr (fun a => by dsimp [n];omega) (B:=B) (e:=e) (by
      intro a
      let s := (tr a 0).length
      have hp : 4*s+2+(s+1)*(2*(A*(s+1)^d)+1)+(s+1) ≤ B*(s+1)^e := hB s
      have q := encodeList_length enc a.2
      have c : 2*a.1.length+1+(encodeList enc a.2).length ≤ s := base_cap a
      change a.2.length+1≤B*(s+1)^e
      omega) (by
      intro a j _
      let s := (tr a 0).length
      have hp : 4*s+2+(s+1)*(2*(A*(s+1)^d)+1)+(s+1) ≤ B*(s+1)^e := hB s
      have c : 2*a.1.length+1+(encodeList enc a.2).length ≤ s := base_cap a
      have q := encodeList_length enc a.2
      have take_le : (a.2.take j).length ≤ a.2.length := by simp [List.length_take]
      have head_size : ∀ w ∈ (a.2.take j).map (v a.1), w.length ≤ A*(s+1)^d := by
        intro w hw
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
        have p := frame_payload_le enc a.2 b (List.mem_of_mem_take hb)
        have f : (pair a.1 (enc b)).length+1 ≤ s+1 := by rw [pair_length]; omega
        exact (vsize (a.1,b)).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left f _))
      have m := serial_bound _ _ head_size
      rw [List.length_map] at m
      have m' := m.trans (Nat.mul_le_mul_right _ (show (a.2.take j).length ≤ s+1 by omega))
      have u := encode_drop_le enc a.2 j
      change (contextState enc a.1 (a.2.drop j) (serial ((a.2.take j).map (v a.1)))).length ≤ B*(s+1)^e
      unfold contextState stateWord
      rw [pair_length,pair_length]
      omega) step
  let src := fun a : Word × List α => pair a.1 (encodeList enc a.2)
  have init : Computes src (fun a => tr a 0) := by
    have cx := fst_ (fun a : Word × List α => a.1) (fun a => encodeList enc a.2)
    have body := snd_ (fun a : Word × List α => a.1) (fun a => encodeList enc a.2)
    exact (cx.both (body.both (constant src []))).computes
  have finish : Computes (fun a => tr a (n a)) (fun a => serial (a.2.map (v a.1))) := by
    have h := (copy (fun a : Word × List α => pair a.1 (pair [false] (serial (a.2.map (v a.1)))))).computes.second.second
    have eq (a : Word × List α) : tr a (n a) = pair a.1 (pair [false] (serial (a.2.map (v a.1)))) := by
      change contextState enc a.1 (a.2.drop (a.2.length+1))
        (serial ((a.2.take (a.2.length+1)).map (v a.1))) = _
      rw [(List.drop_eq_nil_iff).mpr (by omega),List.take_of_length_le (by omega)]
      rfl
    obtain ⟨D,o,C,e,h⟩ := h
    exact ⟨D,o,C,e,by intro a; dsimp only; rw [eq a]; exact h a⟩
  exact (init.then_ loop).then_ finish

#print axioms computes_context_map
end SharpUpper.Canonical.Loop

import CanonicalSerialStep
namespace SharpUpper.Canonical.Loop
open Paper7.NativeDfsControl.Files
open Paper7.ReductionLanguages

theorem advance_cut (v : α → Word) (l : List α) (j : Nat) :
    advance v (l.drop j, serial ((l.take j).map v)) =
      (l.drop (j+1), serial ((l.take (j+1)).map v)) := by
  induction l generalizing j with
  | nil => simp [advance,serial]
  | cons a l ih =>
    cases j with
    | zero => simp [advance,serial]
    | succ j =>
      have previous := ih j
      simp only [List.drop_succ_cons,List.take_succ_cons,List.map_cons,serial,List.flatMap_cons] at *
      generalize h : List.drop j l = t at *
      cases t with
      | nil =>
        simp only [advance,Prod.mk.injEq] at previous ⊢
        exact ⟨previous.1,congrArg (pair (v a) [] ++ ·) previous.2⟩
      | cons b t =>
        simp only [advance,Prod.mk.injEq,List.append_assoc] at previous ⊢
        exact ⟨previous.1,congrArg (pair (v a) [] ++ ·) previous.2⟩

theorem frame_payload_le (enc : α → Word) (l : List α) (a : α) (ha : a ∈ l) :
    (enc a).length ≤ (encodeList enc l).length := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [encoded_cons_length]
    rcases List.mem_cons.mp ha with e | hin
    · subst b; omega
    · have h:=ih hin; omega

theorem encode_drop_le (enc : α → Word) (l : List α) (j : Nat) :
    (encodeList enc (l.drop j)).length ≤ (encodeList enc l).length := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [List.drop_succ_cons,encoded_cons_length]
      exact (ih j).trans (by omega)

theorem serial_bound (p : List Word) (L : Nat) (h : ∀ w ∈ p, w.length ≤ L) :
    (serial p).length ≤ p.length*(2*L+1) := by
  induction p with
  | nil => simp [serial]
  | cons w p ih =>
    have h₁ := h w (by simp)
    have h₂ := ih (fun w hw => h w (by simp [hw]))
    change (pair w [] ++ serial p).length ≤ (p.length+1)*(2*L+1)
    rw [List.length_append,pair_length,List.length_nil,Nat.add_mul,Nat.one_mul]
    omega

/-- Serialize a framed list using a checked physical payload transformer.
The fixed loop is independent of the encoded input's length. -/
theorem computes_serial_map {α : Type} (default : α) (enc v : α → Word)
    (value : Computes enc v) :
    Computes (fun l : List α => encodeList enc l) (fun l => serial (l.map v)) := by
  obtain ⟨A,d,value_size⟩ := value.size_bound
  let tr := fun (l : List α) (j : Nat) => stateWord enc (l.drop j) (serial ((l.take j).map v))
  let n := fun (l : List α) => l.length+1
  have bnd : Paper7.ReductionLanguages.PolyBound
      (fun s => 2*s+1+(s+1)*(2*(A*(s+1)^d)+1)+(s+1)) := by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant |
      apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨B,e,hB⟩ := bnd
  have step :
      Computes (fun p : Σ l, Fin (n l) => false::tr p.1 p.2.val)
        (fun p => decide (p.2.val+1=n p.1)::tr p.1 (p.2.val+1)) := by
    let f := fun p : Σ l, Fin (n l) => (p.1.drop p.2.val,serial ((p.1.take p.2.val).map v))
    apply ((serial_step default enc v value).reindex f).congr
    intro ⟨l,j⟩
    change (l.drop j.val).isEmpty :: stateWord enc (advance v (f ⟨l,j⟩)).1 (advance v (f ⟨l,j⟩)).2 =
      _
    rw [show advance v (f ⟨l,j⟩) = (l.drop (j.val+1), serial ((l.take (j.val+1)).map v))
      from advance_cut v l j.val]
    congr 1
    · have p : (l.drop j.val).isEmpty = true ↔ j.val+1=n l := by
        rw [List.isEmpty_iff,List.drop_eq_nil_iff]
        have lt := j.isLt
        dsimp [n] at *
        omega
      cases h : (l.drop j.val).isEmpty <;> simp_all
  have bound (l : List α) (j : Nat) : (tr l j).length ≤
      2*(tr l 0).length+1+((tr l 0).length+1)*(2*(A*((tr l 0).length+1)^d)+1) := by
    let s := (tr l 0).length
    have size0 : (encodeList enc l).length ≤ s := by
      simp [s,tr,stateWord,pair_length,serial]; omega
    have arg_l : (l.take j).length ≤ s+1 := by
      have p : (l.take j).length ≤ l.length := by simp [List.length_take]
      have r := encodeList_length enc l
      omega
    have vals : ∀ w ∈ (l.take j).map v, w.length ≤ A*(s+1)^d := by
      intro w hw
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
      have e := (frame_payload_le enc l a (List.mem_of_mem_take ha)).trans size0
      exact (value_size a).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.add_le_add_right e 1) _))
    have m := serial_bound _ _ vals
    rw [List.length_map] at m
    have m' := m.trans (Nat.mul_le_mul_right _ arg_l)
    have le := (encode_drop_le enc l j).trans size0
    change (pair (encodeList enc (l.drop j)) (serial ((l.take j).map v))).length ≤ _
    rw [pair_length]
    change 2*(encodeList enc (l.drop j)).length+1+(serial ((l.take j).map v)).length ≤
      2*s+1+(s+1)*(2*(A*(s+1)^d)+1)
    omega
  have loop := computes_trajectory n tr (fun l => by dsimp [n];omega) (B:=B) (e:=e) (by
      intro l
      have hp : 2*(tr l 0).length+1+((tr l 0).length+1)*(2*(A*((tr l 0).length+1)^d)+1)+((tr l 0).length+1) ≤ B*((tr l 0).length+1)^e := hB _
      have q := encodeList_length enc l
      simp only [tr,List.drop_zero,List.take_zero,List.map_nil] at hp ⊢
      have t : (stateWord enc l (serial [])).length ≥ (encodeList enc l).length := by
        simp [stateWord,pair_length]; omega
      dsimp only [n] at ⊢
      omega) (by
      intro l j _
      have hp : 2*(tr l 0).length+1+((tr l 0).length+1)*(2*(A*((tr l 0).length+1)^d)+1)+((tr l 0).length+1) ≤ B*((tr l 0).length+1)^e := hB _
      have b := bound l j
      omega) step
  have init : Computes (fun l : List α => encodeList enc l) (fun l => tr l 0) := by
    exact ((copy _).both (constant (fun l : List α => encodeList enc l) [])).computes
  have finish : Computes (fun l => tr l (n l)) (fun l => serial (l.map v)) := by
    have h := (snd_ (fun _ : List α => [false]) (fun l => serial (l.map v))).computes
    have eq (l : List α) : tr l (n l) = pair [false] (serial (l.map v)) := by
      change stateWord enc (l.drop (l.length+1)) (serial ((l.take (l.length+1)).map v)) = _
      rw [(List.drop_eq_nil_iff).mpr (by omega),List.take_of_length_le (by omega)]
      rfl
    obtain ⟨D,o,C,e,h⟩ := h
    exact ⟨D,o,C,e,by intro l; dsimp only; rw [eq l]; exact h l⟩
  exact (init.then_ loop).then_ finish

#print axioms computes_serial_map
end SharpUpper.Canonical.Loop

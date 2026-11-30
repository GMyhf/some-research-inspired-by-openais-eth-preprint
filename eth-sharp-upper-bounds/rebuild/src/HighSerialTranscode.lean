import HighBranchRowsStep

namespace SharpETH.HighLaunch
open Paper7 Paper7.NativeDfsControl.Files Paper7.ReductionLanguages
open SharpUpper.Canonical (encodeList serial)
open SharpUpper.Canonical.Loop
set_option autoImplicit false
set_option warningAsError true

private theorem serial_cons {α : Type} (enc : α → Word) (a : α) (xs : List α) :
    serial ((a::xs).map enc) = pair (enc a) (serial (xs.map enc)) := by
  simp [serial,SharpETH.Compact.NativeSupportNormalize.pair_cat]

private theorem serial_empty {α : Type} (enc : α → Word) (xs : List α) :
    (serial (xs.map enc)).length=0 ↔ xs=[] := by
  cases xs with
  | nil => simp [serial]
  | cons a xs =>
    rw [serial_cons,exact_pair_length]
    simp

private theorem serial_count {α : Type} (enc : α→Word) (xs : List α) :
    xs.length ≤ (serial (xs.map enc)).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [serial_cons,exact_pair_length,List.length_cons]
    omega

private theorem serial_payload {α : Type} (enc : α→Word) (xs : List α) (a : α) (ha : a∈xs) :
    (enc a).length ≤ (serial (xs.map enc)).length := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [serial_cons,exact_pair_length]
    rcases List.mem_cons.mp ha with eq | member
    · subst x; omega
    · have h := ih member
      omega

private theorem serial_drop {α : Type} (enc : α→Word) (xs : List α) (j : ℕ) :
    (serial ((xs.drop j).map enc)).length ≤ (serial (xs.map enc)).length := by
  induction j generalizing xs with
  | zero => rfl
  | succ j ih =>
    cases xs with
    | nil => simp [serial]
    | cons a xs =>
      rw [List.drop_succ_cons,serial_cons,exact_pair_length]
      have h := ih xs
      omega

private theorem physical_frame : Prints (fun x : Word=>x) SharpUpper.Canonical.frame := by
  apply ((substitute (fun x : Word=>x) (fun b=>[true,b])).append (constant _ [false])).congr
  intro x
  induction x with
  | nil => rfl
  | cons b x ih =>
    change true::b::(x.flatMap (fun t=>[true,t])++[false]) = true::b::SharpUpper.Canonical.frame x
    exact congrArg (fun y=>true::b::y) ih

private theorem tc_step {α : Type} (z : α) (enc out : α→Word) (payload : Computes enc out) :
    Computes (fun s : List α × Word=>false::pair (serial (s.1.map enc)) s.2)
      (fun s=>s.1.isEmpty::pair (serial (s.1.tail.map enc))
        (s.2++(if s.1.isEmpty then [] else true::SharpUpper.Canonical.frame (out (s.1.headD z))))) := by
  let src := fun s : List α × Word=>false::pair (serial (s.1.map enc)) s.2
  let p := dropOne (fun _ : List α × Word=>false)
    (fun s=>pair (serial (s.1.map enc)) s.2)
  have packet : Prints src (fun s=>pair (enc (s.1.headD z)) (serial (s.1.tail.map enc))) := by
    apply (p.first.ifEmpty (constant src (pair (enc z) [])) p.first).congr
    intro s
    change (if (serial (s.1.map enc)).length=0 then pair (enc z) [] else serial (s.1.map enc)) = _
    rcases s with ⟨xs,b⟩
    cases xs with
    | nil => rfl
    | cons a xs =>
      have h : (serial ((a::xs).map enc)).length≠0 := by
        rw [serial_cons,exact_pair_length]
        omega
      rw [if_neg h,serial_cons]
      rfl
  have flag : Prints src (fun s=>[s.1.isEmpty]) := by
    apply (p.first.ifEmpty (constant src [true]) (constant src [false])).congr
    intro s
    change (if (serial (s.1.map enc)).length=0 then [true] else [false])=[s.1.isEmpty]
    rcases s with ⟨xs,b⟩
    cases xs with
    | nil => rfl
    | cons a xs =>
      have h : (serial ((a::xs).map enc)).length≠0 := by
        rw [serial_cons,exact_pair_length]
        omega
      rw [if_neg h]
      rfl
  let trans := packet.first.computes.then_ (payload.reindex (fun s : List α × Word=>s.1.headD z))
  let step := (constant src [true]).computes.append (trans.then_ (physical_frame.reindex (fun s : List α × Word=>out (s.1.headD z))).computes)
  let tail := packet.second
  apply (flag.computes.append (tail.computes.both
    (p.second.computes.append (Computes.selectEmpty p.first.computes
      (constant src []).computes step)))).congr
  intro s
  simp only [List.singleton_append]
  rcases s with ⟨xs,b⟩
  cases xs with
  | nil => rfl
  | cons a xs =>
    have h : (serial ((a::xs).map enc)).length≠0 := by
      rw [serial_cons,exact_pair_length]
      omega
    rw [if_neg h]
    rfl

/-- Checked physical re-framing of a stream of length prefixes into a
canonical ragged list; transforms each physical payload once. -/
theorem serial_to_ragged {α : Type} (z : α) (enc out : α→Word) (payload : Computes enc out) :
    Computes (fun xs : List α=>serial (xs.map enc)) (encodeList out) := by
  let emit := fun a : α=>true::SharpUpper.Canonical.frame (out a)
  let buf := fun xs : List α=>xs.flatMap emit
  let st := fun (xs : List α) (j : ℕ)=>pair (serial ((xs.drop j).map enc)) (buf (xs.take j))
  let N := fun xs : List α=>xs.length+1
  have advance (xs : List α) (j : Fin (N xs)) :
      (pair (serial (((xs.drop j.val).tail).map enc))
        (buf (xs.take j.val)++(if (xs.drop j.val).isEmpty then [] else emit ((xs.drop j.val).headD z)))) =
        st xs (j.val+1) := by
    by_cases hj : j.val<xs.length
    · rw [show xs.drop j.val=(xs[j.val])::xs.drop (j.val+1) from List.drop_eq_getElem_cons hj]
      change pair (serial ((xs.drop (j.val+1)).map enc))
        (buf (xs.take j.val)++emit xs[j.val]) =
        pair (serial ((xs.drop (j.val+1)).map enc)) (buf (xs.take (j.val+1)))
      rw [List.take_succ_eq_append_getElem hj]
      simp only [buf,List.flatMap_append,List.flatMap_singleton]
    · have le : xs.length≤j.val := by omega
      have le' : xs.length≤j.val+1 := by omega
      rw [List.drop_eq_nil_iff.mpr le,List.take_of_length_le le]
      change pair [] (buf xs++[]) = pair (serial ((xs.drop (j.val+1)).map enc)) (buf (xs.take (j.val+1)))
      rw [List.append_nil,List.drop_eq_nil_iff.mpr le',List.take_of_length_le le']
      rfl
  have one : Computes (fun p : Σ xs, Fin (N xs)=>false::st p.1 p.2.val)
      (fun p=>decide (p.2.val+1=N p.1)::st p.1 (p.2.val+1)) := by
    apply ((tc_step z enc out payload).reindex (fun p : Σ xs, Fin (N xs)=>
      (p.1.drop p.2.val,buf (p.1.take p.2.val)))).congr
    intro ⟨xs,j⟩
    change (xs.drop j.val).isEmpty::(pair _ _) = _
    rw [advance xs j]
    congr 1
    rw [Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq,List.drop_eq_nil_iff]
    have h := j.isLt
    dsimp [N] at *
    omega
  obtain ⟨A,a,sz⟩ := payload.size_bound
  obtain ⟨B,b,bound⟩ : PolyBound (fun s=>s+1+s*(2*(A*(s+1)^a)+2)) := by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant |
      apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  have sizes (xs : List α) (j : ℕ) : (st xs j).length≤B*((st xs 0).length+1)^b := by
    let s := (st xs 0).length
    have raw : (serial (xs.map enc)).length≤s := by
      simp [s,st,buf,exact_pair_length]
      omega
    have rows := serial_count enc xs
    have total := serial_drop enc xs j
    have acc : (buf (xs.take j)).length ≤ (xs.take j).length*(2*(A*(s+1)^a)+2) := by
      have est (x : α) (hx : x∈xs.take j) : (emit x).length≤2*(A*(s+1)^a)+2 := by
        have h := (serial_payload enc xs x (List.mem_of_mem_take hx)).trans raw
        have g := (sz x).trans (Nat.mul_le_mul_left A
          (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) a))
        simp only [emit,List.length_cons,SharpUpper.Canonical.frame_length]
        omega
      have sum (ys : List α) (h : ∀ y∈ys,(emit y).length≤2*(A*(s+1)^a)+2) :
          (buf ys).length≤ys.length*(2*(A*(s+1)^a)+2) := by
        induction ys with
        | nil => simp [buf]
        | cons y ys ih =>
          have head := h y List.mem_cons_self
          have tail := ih (fun t e=>h t (List.mem_cons_of_mem _ e))
          simp only [buf,List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul] at *
          omega
      exact sum _ est
    have ord : (xs.take j).length ≤ s := (List.length_take_le' ..).trans (rows.trans raw)
    have tt := acc.trans (Nat.mul_le_mul_right _ ord)
    have cap : s+1+s*(2*(A*(s+1)^a)+2)≤B*(s+1)^b := bound s
    have eq : s=2*(serial (xs.map enc)).length+1 := by simp [s,st,buf,exact_pair_length]
    change (st xs j).length≤B*(s+1)^b
    change (pair (serial ((xs.drop j).map enc)) (buf (xs.take j))).length ≤ _
    rw [exact_pair_length]
    omega
  have fuel (xs : List α) : N xs≤B*((st xs 0).length+1)^b := by
    have q := sizes xs 0
    have r := serial_count enc xs
    change (pair (serial (xs.map enc)) []).length ≤ B*((st xs 0).length+1)^b at q
    rw [exact_pair_length,List.length_nil] at q
    dsimp [N]
    omega
  have all := computes_trajectory N st (fun xs=>Nat.zero_lt_succ xs.length) (B:=B) (e:=b)
    fuel (fun xs j _=>sizes xs j) one
  let p := copy (fun xs : List α=>serial (xs.map enc))
  have boot : Computes (fun xs=>serial (xs.map enc)) (fun xs=>st xs 0) :=
    (p.both (constant _ [])).computes
  have done : Computes (fun xs=>st xs (N xs)) (encodeList out) := by
    let readout := (copy (fun xs=>st xs (N xs))).second
    apply (readout.append (constant _ [false])).computes.congr
    intro xs
    change buf (xs.take (N xs))++[false]=encodeList out xs
    rw [List.take_of_length_le (Nat.le_succ xs.length)]
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [buf,List.flatMap_cons,List.append_assoc] at ih ⊢
      rw [ih]
      rfl
  exact (boot.then_ all).then_ done

#print axioms serial_to_ragged
end SharpETH.HighLaunch

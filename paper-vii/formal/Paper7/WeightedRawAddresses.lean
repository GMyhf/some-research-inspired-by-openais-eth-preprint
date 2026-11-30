import Paper7.WeightedRawParser

/-! Physical numbering of heterogeneous private threshold bits.  A private
name is obtained by scanning the preceding stored widths and doing binary
ripple additions. No finite-equivalence oracle occurs in the writer. -/

namespace Paper7.WeightedRaw.Addresses
open BitStream
open scoped BigOperators

def sumWords (W : ℕ) : List ℕ → AddressRun
  | [] => ⟨low W 0 [],0,W,0⟩
  | x::xs =>
    let t := sumWords W xs
    let a := runRipple W (low W x []) t.tape false []
    ⟨a.tape,t.reads+a.reads+W,t.writes+a.writes+W,t.gates+a.gates⟩

theorem sumWords_spec (W : ℕ) (xs : List ℕ) :
    sumWords W xs = ⟨low W xs.sum [],3*W*xs.length,(2*xs.length+1)*W,5*W*xs.length⟩ := by
  induction xs with
  | nil => simp [sumWords]
  | cons x xs ih =>
    rw [sumWords,ih,indexed_add]
    simp only [digit,Bool.false_eq_true,if_false,Nat.add_zero,List.sum_cons,List.length_cons]
    congr 1 <;> ring

def prefixWidth (p : Input) (k : ℕ) : ℕ := ((p.1.take k).map Sigma.fst).sum

theorem prefix_sum (p : Input) (k : ℕ) (hk : k≤p.1.length) :
    prefixWidth p k = ∑i : Fin k, width p (Fin.castLE hk i) := by
  have e : List.ofFn (fun i : Fin k => p.1.get (Fin.castLE hk i)) = p.1.take k := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,List.length_take,Nat.min_eq_left hk]
    · intro i hi hj
      simp only [List.getElem_ofFn,List.getElem_take,List.get_eq_getElem,Fin.coe_castLE]
  rw [prefixWidth,←e,List.map_ofFn,List.sum_ofFn]
  rfl

theorem prefix_le (p : Input) (k : ℕ) : prefixWidth p k ≤ totalWidth p := by
  rw [widths_list]
  have h := congrArg (fun xs : List Row => (xs.map Sigma.fst).sum) (List.take_append_drop k p.1)
  simp only [List.map_append,List.sum_append] at h
  unfold prefixWidth
  omega

def add (W x : ℕ) (t : AddressRun) : AddressRun :=
  let a := runRipple W (low W x []) t.tape false []
  ⟨a.tape,t.reads+a.reads+W,t.writes+a.writes+W,t.gates+a.gates⟩

theorem add_spec (W x y : ℕ) (t : AddressRun) (h : t.tape=low W y []) :
    add W x t = ⟨low W (x+y) [],t.reads+3*W,t.writes+2*W,t.gates+5*W⟩ := by
  rw [add,h,indexed_add]
  simp only [digit,Bool.false_eq_true,if_false,Nat.add_zero]
  congr 1 <;> omega

def name (p : Input) (W : ℕ) : WeightedCNF.Input (width p) → AddressRun
  | .inl i => ⟨low W i.val [],W,W,0⟩
  | .inr v =>
    let first := sumWords W ((p.1.take v.1.val).map Sigma.fst)
    add W p.1.length (add W v.2.val first)

theorem name_tape (p : Input) (W : ℕ) (v : WeightedCNF.Input (width p)) :
    (name p W v).tape = low W (SerializedWeights.inputs (width p) v).val [] := by
  cases v with
  | inl i => rfl
  | inr v =>
    rw [name,sumWords_spec,add_spec W v.2.val _ _ rfl,add_spec W p.1.length _ _ rfl]
    rw [SerializedWeights.native_index,←prefix_sum p v.1.val v.1.isLt.le]
    change low W (p.1.length+(v.2.val+prefixWidth p v.1.val)) [] = _
    congr 1
    omega

theorem name_cost (p : Input) (W : ℕ) (v : WeightedCNF.Input (width p)) :
    (name p W v).reads+(name p W v).writes+(name p W v).gates ≤
      30*(p.1.length+1)*(W+1) := by
  cases v with
  | inl i => simp only [name,Nat.add_zero]; nlinarith
  | inr v =>
    rw [name,sumWords_spec,add_spec W v.2.val _ _ rfl,add_spec W p.1.length _ _ rfl]
    simp only [List.length_map,List.length_take]
    have h : min v.1.val p.1.length ≤ p.1.length := Nat.min_le_right _ _
    nlinarith

def emit (p : Input) (W : ℕ) (v : WeightedCNF.Input (width p)) (tail : Tape) : Tape :=
  (name p W v).tape ++ tail

theorem low_append (W x : ℕ) (tail : Tape) : low W x [] ++ tail = low W x tail := by
  induction W generalizing x with
  | zero => rfl
  | succ W ih => simp only [low,List.cons_append,ih]

theorem emits_original (p : Input) (v : WeightedCNF.Input (width p)) (tail : Tape) :
    emit p (addressWidth (p.1.length+totalWidth p)) v tail =
      ((address (p.1.length+totalWidth p)).via (SerializedWeights.inputs (width p))).put v tail := by
  rw [emit,name_tape,low_append]
  rfl

theorem width_le (n : ℕ) : addressWidth n ≤ n := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  exact (Nat.lt_two_pow_self (n:=n)).le

theorem raw_name_cost (p : Input) (v : WeightedCNF.Input (width p)) :
    let W := addressWidth (p.1.length+totalWidth p)
    (name p W v).reads+(name p W v).writes+(name p W v).gates ≤
      30*((file.bits p).length+1)^2 := by
  have a := name_cost p (addressWidth (p.1.length+totalWidth p)) v
  have b := size_lower p
  have c := width_le (p.1.length+totalWidth p)
  unfold scale at b
  dsimp only
  calc
    _ ≤ 30*(p.1.length+1)*(addressWidth (p.1.length+totalWidth p)+1) := a
    _ ≤ 30*((file.bits p).length+1)^2 := by nlinarith

end Paper7.WeightedRaw.Addresses
#print axioms Paper7.WeightedRaw.Addresses.emits_original
#print axioms Paper7.WeightedRaw.Addresses.raw_name_cost

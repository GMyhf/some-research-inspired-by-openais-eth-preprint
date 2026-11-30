import Paper7.DNNFOriginalCompiler

/-! Direct postorder indexing from the binary source tree. Lookup walks a
single root-to-node path. Every recounted subtree node and each tested branch
contributes to the measured work. -/
namespace Paper7.DNNF.OrdinaryTree.Binary

variable {V : Type}

def measure : Binary V → ℕ × ℕ
  | .leaf _ => (1,1)
  | .pass _ q | .forget _ q =>
    let a := measure q
    (a.1+1,a.2+1)
  | .join _ p q =>
    let a := measure p
    let b := measure q
    (a.1+b.1+1,a.2+b.2+1)

theorem measure_spec (t : Binary V) : measure t = (t.size,t.size) := by
  induction t <;> simp_all [measure,size]

def lookup : (t : Binary V) → ℕ → t.Occ × ℕ
  | .leaf _, _ => ((),1)
  | .pass _ q, n | .forget _ q, n =>
    let a := measure q
    if n < a.1 then
      let found := lookup q n
      (some found.1,a.2+1+found.2)
    else (none,a.2+1)
  | .join _ p q, n =>
    let a := measure p
    if n < a.1 then
      let found := lookup p n
      (some (.inl found.1),a.2+1+found.2)
    else
      let b := measure q
      if n < a.1+b.1 then
        let found := lookup q (n-a.1)
        (some (.inr found.1),a.2+b.2+2+found.2)
      else (none,a.2+b.2+2)

theorem lookup_code (t : Binary V) (n : ℕ) (hn : n < t.size) :
    t.code (lookup t n).1 = n := by
  induction t generalizing n with
  | leaf b =>
    change n < 1 at hn
    change 0 = n
    omega
  | pass b q ih =>
    by_cases h : n < q.size
    · simpa only [lookup,measure_spec,if_pos h,code] using ih n h
    · simp only [lookup,measure_spec,if_neg h,code]
      change n < q.size+1 at hn
      omega
  | forget v q ih =>
    by_cases h : n < q.size
    · simpa only [lookup,measure_spec,if_pos h,code] using ih n h
    · simp only [lookup,measure_spec,if_neg h,code]
      change n < q.size+1 at hn
      omega
  | join b p q hp hq =>
    change n < p.size+q.size+1 at hn
    by_cases small : n < p.size
    · simpa only [lookup,measure_spec,if_pos small,code] using hp n small
    · by_cases mid : n < p.size+q.size
      · simp only [lookup,measure_spec,if_neg small,if_pos mid,code]
        rw [hq (n-p.size) (by omega)]
        omega
      · simp only [lookup,measure_spec,if_neg small,if_neg mid,code]
        omega

theorem lookup_eq (t : Binary V) (i : Fin t.size) :
    (lookup t i.val).1 = t.index.symm i := by
  apply t.code_injective
  rw [lookup_code t i.val i.isLt]
  exact (congrArg Fin.val (t.index.apply_symm_apply i)).symm

theorem lookup_cost (t : Binary V) (n : ℕ) :
    (lookup t n).2 ≤ 3*(t.size+1)^2 := by
  induction t generalizing n with
  | leaf => simp [lookup,size]
  | pass b q ih =>
    by_cases h : n < q.size <;> simp only [lookup,measure_spec,h,if_true,if_false,size]
    · nlinarith [ih n]
    · nlinarith only [Nat.zero_le q.size,Nat.zero_le (q.size^2)]
  | forget v q ih =>
    by_cases h : n < q.size <;> simp only [lookup,measure_spec,h,if_true,if_false,size]
    · nlinarith [ih n]
    · nlinarith only [Nat.zero_le q.size,Nat.zero_le (q.size^2)]
  | join b p q hp hq =>
    by_cases small : n < p.size
    · simp only [lookup,measure_spec,if_pos small,size]
      nlinarith only [hp n,Nat.zero_le q.size,Nat.zero_le p.size,
        Nat.zero_le (p.size*q.size),Nat.zero_le (q.size^2)]
    · by_cases mid : n < p.size+q.size
      · simp only [lookup,measure_spec,if_neg small,if_pos mid,size]
        nlinarith only [hq (n-p.size),Nat.zero_le q.size,Nat.zero_le p.size,
          Nat.zero_le (p.size*q.size),Nat.zero_le (p.size^2)]
      · simp only [lookup,measure_spec,if_neg small,if_neg mid,size]
        nlinarith only [Nat.zero_le (p.size+q.size),Nat.zero_le ((p.size+q.size)^2)]

def rawCode : (t : Binary V) → t.Occ → ℕ × ℕ
  | .leaf _, _ => (0,1)
  | .pass _ q, none | .forget _ q, none =>
    let a := measure q
    (a.1,a.2+1)
  | .pass _ q, some i | .forget _ q, some i =>
    let a := rawCode q i
    (a.1,a.2+1)
  | .join _ p q, none =>
    let a := measure p
    let b := measure q
    (a.1+b.1,a.2+b.2+1)
  | .join _ p _, some (.inl i) =>
    let a := rawCode p i
    (a.1,a.2+1)
  | .join _ p q, some (.inr j) =>
    let a := measure p
    let b := rawCode q j
    (a.1+b.1,a.2+b.2+1)

theorem raw_code (t : Binary V) (j : t.Occ) :
    (rawCode t j).1 = t.code j ∧ (rawCode t j).2 ≤ t.size := by
  induction t with
  | leaf => exact ⟨rfl,le_rfl⟩
  | pass b q ih =>
    cases j with
    | none => simp [rawCode,measure_spec,code,size]
    | some j => exact ⟨(ih j).1,Nat.add_le_add_right (ih j).2 1⟩
  | forget v q ih =>
    cases j with
    | none => simp [rawCode,measure_spec,code,size]
    | some j => exact ⟨(ih j).1,Nat.add_le_add_right (ih j).2 1⟩
  | join b p q hp hq =>
    rcases j with _ | i | j
    · simp [rawCode,measure_spec,code,size]
    · exact ⟨(hp i).1,Nat.add_le_add_right ((hp i).2.trans (Nat.le_add_right _ _)) 1⟩
    · simp only [rawCode,measure_spec,code,size,(hq j).1,true_and]
      exact Nat.add_le_add_right (Nat.add_le_add_left (hq j).2 _) _

theorem child_number (t : Binary V) (i : Fin t.size) (j : (t.item i).Occ) (sm) :
    (rawCode t (t.put (t.index.symm i) j)).1 = (t.child i j sm).val ∧
      (rawCode t (t.put (t.index.symm i) j)).2 ≤ t.size := raw_code _ _

end Paper7.DNNF.OrdinaryTree.Binary

#print axioms Paper7.DNNF.OrdinaryTree.Binary.lookup_eq
#print axioms Paper7.DNNF.OrdinaryTree.Binary.lookup_cost
#print axioms Paper7.DNNF.OrdinaryTree.Binary.child_number

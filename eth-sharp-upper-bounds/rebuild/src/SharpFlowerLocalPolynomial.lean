import SharpFlowerFirstMin
import SharpFlowerScanBudget

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

private theorem pair_length (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

private theorem fold_max_le (xs : List ℕ) (a B : ℕ)
    (bound : ∀ x∈xs,x≤B) (ab : a≤B) : xs.foldl max a≤B := by
  induction xs generalizing a with
  | nil => exact ab
  | cons x xs ih =>
    exact ih (max a x) (fun y yh=>bound y (List.mem_cons_of_mem _ yh)) (max_le ab (bound x (by simp)))

theorem visit_room_bound (q : Query) (W : ℕ→ℕ) (Q : ℕ)
    (h : ∀ j<q.rows.length,W j≤Q) :
    spaceAt q.live W q.rows.length≤72*((q.live 0).length+1)+28*Q+64 := by
  unfold spaceAt
  apply fold_max_le _ _ _ _ (Nat.zero_le _)
  intro x mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  have fit := List.mem_range.mp hj
  have a := live_len q j
  have b := live_len q (j+1)
  have z := h j fit
  unfold room sweepTime width
  rw [source_length,source_length]
  simp only [List.length_cons,max_le_iff]
  omega

theorem controller_tariff (state : ℕ→Word) (T W : ℕ→ℕ) (n B Q : ℕ)
    (len : ∀ j≤n, (state j).length≤B)
    (time : ∀ j<n, T j≤Q) (space : ∀ j<n, W j≤Q) :
    spent state T n≤n*(72*(B+1)+28*Q+64) ∧
      spaceAt state W n≤72*(B+1)+28*Q+64 := by
  let price := 72*(B+1)+28*Q+64
  have each (j : ℕ) (hj:j<n) : fee (state j) (state (j+1)) (T j)≤price := by
    have a := len j (by omega)
    have b := len (j+1) (by omega)
    have t := time j hj
    unfold fee callPrice sweepTime width price
    rw [source_length,source_length]
    simp only [List.length_cons]
    omega
  have all_ (m : ℕ) (hm:m≤n) : spent state T m≤m*price := by
    induction m with
    | zero => simp [spent]
    | succ m ih =>
      simp only [spent,List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
      rw [Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (each m (by omega))
  refine ⟨all_ n le_rfl,?_⟩
  unfold spaceAt
  apply fold_max_le _ _ _ _ (Nat.zero_le _)
  intro x mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  have bound := List.mem_range.mp hj
  have a := len j (by omega)
  have b := len (j+1) (by omega)
  have z := space j bound
  unfold room sweepTime width
  rw [source_length,source_length]
  simp only [List.length_cons,max_le_iff]
  omega

#print axioms controller_tariff
def localStepTariff (B A a K b C c U e : ℕ) : ℕ :=
  U*B^e + C*(2*B)^c + K*(2*B)^b + B*(72*B+28*(A*B^a)+64)

/-- Positive verifier for one candidate, with an explicit polynomial
majorant in the actual input word length for both ordinary time and
all-prefix physical tape radius, not an opaque existential tariff. -/
theorem actual_first_min_poly (k d : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a K b C c U e : ℕ, ∀ p : Entry d,
    let P:=localStepTariff (p.input.length+2) A a K b C c U e
    ∃ t≤P, ∃ R≤P,
      FileCall.Returns Z o (Fields.word p.input) (Fields.word (p.result k)) t R := by
  obtain ⟨Z,o,A,a,K,b,C,c,U,e,run_⟩ := actual_first_min k d
  refine ⟨Z,o,A,a,K,b,C,c,U,e,?_⟩
  intro p
  let q:=p.cand.q
  let B:=p.input.length+2
  let fee_ := fun j=>A*((q.tick j).input.length+1)^a
  let fijo := K*((q.live 0).length+(q.live q.rows.length).length+1)^b
  let bundle:=C*(p.cand.input.length+p.cand.scanResult.length+1)^c
  let overhead:=U*B^e
  have old : (q.live 0).length ≤ p.cand.input.length := by
    change (frame q.H q.target q.w 0 q.rows).length ≤
      (pair (tally p.cand.M) (frame q.H q.target q.w 0 q.rows)).length
    rw [pair_length]
    omega
  have raw : p.cand.input.length≤p.input.length := by
    unfold Entry.input
    rw [pair_length]
    omega
  have live0 : (q.live 0).length+2≤B := Nat.add_le_add_right (old.trans raw) _
  have sc : p.cand.scanResult.length≤(q.live 0).length := by
    change (frame q.H q.target q.w (q.rows.countP q.ok) []).length
      ≤ (frame q.H q.target q.w 0 q.rows).length
    rw [packed_length,packed_length]
    simp
  have tick (j : ℕ) (hj : j<q.rows.length) : fee_ j≤A*B^a := by
    have x := Nat.add_le_add_right (one_clause_room q j hj) 1
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (x.trans live0) _)
  have row : q.rows.length≤B := by
    have f : (q.live 0).length=2*q.n+2*q.target+2*q.w+q.rows.length*(2*q.n+1)+3 := by
      simp [Query.live,packed_length]
    have lower := Nat.mul_le_mul_left q.rows.length (show 1≤2*q.n+1 by omega)
    rw [Nat.mul_one] at lower
    omega
  have tally_ : spent q.live fee_ q.rows.length≤B*(72*B+28*(A*B^a)+64) := by
    apply (visit_fee_bound q fee_ _ tick).trans
    exact Nat.mul_le_mul row (by omega)
  have radius : spaceAt q.live fee_ q.rows.length≤72*B+28*(A*B^a)+64 :=
    (visit_room_bound q fee_ _ tick).trans (by omega)
  have fijo_ : fijo≤K*(2*B)^b := by
    have h := live_len q q.rows.length
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have bundle_ : bundle≤C*(2*B)^c := by
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have D : 1≤B := by dsimp [B];omega
  have rPay : 72*B+28*(A*B^a)+64≤ B*(72*B+28*(A*B^a)+64) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (72*B+28*(A*B^a)+64) D
  obtain ⟨t,ht,ret⟩ := run_ p
  change t≤overhead+bundle+fijo+spent q.live fee_ q.rows.length at ht
  refine ⟨t,?_,overhead+bundle+max fijo (spaceAt q.live fee_ q.rows.length),?_,ret⟩
  · change t≤localStepTariff B A a K b C c U e
    unfold localStepTariff
    omega
  · change _≤localStepTariff B A a K b C c U e
    unfold localStepTariff
    have h : max fijo (spaceAt q.live fee_ q.rows.length)≤K*(2*B)^b+B*(72*B+28*(A*B^a)+64) :=
      max_le (by omega) (by omega)
    omega

#print axioms actual_first_min_poly
#print axioms visit_room_bound
end ETHSharpOuter.SparseDfs.Flower



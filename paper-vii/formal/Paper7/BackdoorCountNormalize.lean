import Paper7.BackdoorCountStream

/-! Canonical multilinear input coefficients. Repeated variables inside
one product collapse on bits, repeated monomials cancel in pairs, and
the executable normalization feeds the actual leaf-count pipeline. -/

namespace Paper7.QuadraticVerifier.BackdoorCount
open scoped BigOperators

def toggle (t : Support n) (s : List (Support n)) := if t∈s then s.erase t else t::s

def normalize : List (List (Fin n)) → List (Support n)
  | [] => []
  | x::xs => toggle x.toFinset (normalize xs)

theorem toggle_nodup (t : Support n) (s : List (Support n)) (h : s.Nodup) : (toggle t s).Nodup := by
  unfold toggle; split_ifs with inside
  · exact h.erase _
  · exact List.nodup_cons.mpr ⟨inside,h⟩

theorem normalized (s : List (List (Fin n))) : (normalize s).Nodup := by
  induction s with
  | nil => exact List.nodup_nil
  | cons _ _ ih => exact toggle_nodup _ _ ih

theorem toggle_eval (t : Support n) (s : List (Support n)) (x : X n) :
    sparseEval (toggle t s) x = (∏ i∈t,x i)+sparseEval s x := by
  unfold toggle
  split_ifs with h
  · have p := (List.perm_cons_erase h).map (fun U : Support n => ∏ i∈U,x i)
    have eq := p.sum_eq
    change sparseEval s x=(∏ i∈t,x i)+sparseEval (s.erase t) x at eq
    rw [eq,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  · rfl

theorem product_indicator (U : Support n) (x : X n) :
    (∏ i∈U,x i) = if U⊆ones x then 1 else 0 := by
  split_ifs with yes
  · exact Finset.prod_eq_one (fun i hi => (mem_ones ..).mp (yes hi))
  · obtain ⟨i,hi,off⟩ := Finset.not_subset.mp yes
    exact Finset.prod_eq_zero hi ((field_zero_or_one _).resolve_right (fun h => off ((mem_ones ..).mpr h)))

theorem collapse (s : List (Fin n)) (x : X n) : (∏ i∈s.toFinset,x i)=(s.map x).prod := by
  rw [product_indicator]
  induction s with
  | nil => simp
  | cons i rest ih =>
    have bit := field_zero_or_one (x i)
    rw [List.map_cons,List.prod_cons,←ih]
    rcases bit with h | h <;> simp [h,Finset.insert_subset_iff]

def rawEval (s : List (List (Fin n))) (x : X n) : F := (s.map (fun v => (v.map x).prod)).sum

theorem normalize_eval (s : List (List (Fin n))) (x : X n) : sparseEval (normalize s) x=rawEval s x := by
  induction s with
  | nil => rfl
  | cons v vs ih => rw [normalize,toggle_eval,collapse,ih]; rfl

theorem normalized_anf (L : Input n r) (j : Fin r) (nd : (L j).Nodup) (x : X n) :
    sparseEval (L j) x=NormalBarrier.anf (Backdoor.coeff (supports L) j) (ones x) := by
  rw [sparseEval,←List.sum_toFinset _ nd]
  simp_rw [product_indicator]
  change (∑ U ∈ (L j).toFinset, if U⊆ones x then (1:F) else 0) =
    ∑ U ∈ (ones x).powerset, if U∈(L j).toFinset then 1 else 0
  rw [←Finset.sum_filter,←Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext U; simp [and_comm]

def rawAccepted (L : Fin r→List (List (Fin n))) : Finset (X n) := Finset.univ.filter (fun x => ∀j,rawEval (L j) x=0)

theorem raw_count (L : Fin r→List (List (Fin n))) (permitted : Support n) (b : ℕ) {v : ℤ}
    (success : searchCount (fun j => normalize (L j)) permitted b=some v) : v=(rawAccepted L).card := by
  rw [(search_correct _ _ _).2.1 v success]
  congr 2
  ext x; simp [accepted,rawAccepted,normalize_eval]

end Paper7.QuadraticVerifier.BackdoorCount

#print axioms Paper7.QuadraticVerifier.BackdoorCount.normalize_eval
#print axioms Paper7.QuadraticVerifier.BackdoorCount.raw_count

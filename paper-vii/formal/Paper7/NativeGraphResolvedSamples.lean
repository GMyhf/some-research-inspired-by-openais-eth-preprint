import Paper7.NativeGraphEndpointSample

/-! Compare the graph-only integer computation on a sampled row to
the original four-word assignment, including alias and tie cases. -/
namespace Paper7.NativeGraphTrial
open NativeGraphLabels NativePhysicalSlots.Packing MainConditional MainLayout
attribute [local instance] Classical.propDecidable
variable {a E V B:ℕ} (x:Fin E→Fin V) (y:Fin E→Fin B)

noncomputable def history (a:ℕ) (j:ℕ):ℕ:=(pickWord x y (state x y a j) j).val
theorem history_fits (j:ℕ):history x y a j<W a:=(pickWord x y (state x y a j) j).isLt

theorem numeric_code (c:ℕ) (fit:c<W a):↑(finFunctionFinEquiv (code a c))=c:=by
  rw [code,Equiv.apply_symm_apply];exact Nat.mod_eq_of_lt fit

theorem entry (t c:ℕ) (fit:c<W a) (j:Keys (Fin V) (Fin B)) (u:NativePhysicalSlots.Packing.Label a):
    (finFunctionFinEquiv ((trial (state x y a t) t c j).getD u)).val=
      resolved (history x y a) t c (key j) (finFunctionFinEquiv u).val:=by
  unfold trial resolved
  rcases lt_trichotomy (key j) t with h|h|h
  · rw [if_pos h,if_neg h.ne,preserved x y t j h];exact numeric_code _ (history_fits x y _)
  · simp only [if_pos h,if_neg (show ¬key j<t by omega),Option.getD_some];exact numeric_code _ fit
  · simp only [if_neg h.not_gt,if_neg h.ne',blank x y t j h.le,Option.getD_none]

def ids {n:ℕ} (f:Fin E→Fin n) (j:ℕ):ℕ:=if h:j<E then (f ⟨j,h⟩).val else 0
theorem original_id {n:ℕ} (f:Fin E→Fin n) (j:Fin E):ids f j.val=(f j).val:=by rw [ids,dif_pos j.isLt]

theorem sample_flags (t c:ℕ) (fit:c<W a) (z:Case E a):
    meaning (ids x) (history x y a) false V t c z.1.1 z.1.2 (parts z 2) (parts z 3) ∧
    meaning (ids y) (history x y a) true V t c z.1.1 z.1.2 (parts z 4) (parts z 5) ↔
    accepts x y (trial (state x y a t) t c) z:=by
  let p:=trial (state x y a t) t c;let i:=z.1.1;let j:=z.1.2;let u:=z.2
  have same (p q:NativePhysicalSlots.Packing.Label a): (finFunctionFinEquiv p).val=(finFunctionFinEquiv q).val↔p=q:=
    ⟨fun h=>finFunctionFinEquiv.injective (Fin.ext h),fun h=>h ▸ rfl⟩
  have l:=entry x y t c fit (.inl (x i)) (u 0)
  have r:=entry x y t c fit (.inl (x j)) (u 1)
  have b:=entry x y t c fit (.inr (y i)) (u 2)
  have d:=entry x y t c fit (.inr (y j)) (u 3)
  simp only [key_left,key_right] at l r b d
  unfold meaning;rw [original_id,original_id,original_id,original_id]
  let H:=history x y a
  change (((x i).val=(x j).val ∨ resolved H t c (x i).val (finFunctionFinEquiv (u 0)).val=
      resolved H t c (x j).val (finFunctionFinEquiv (u 1)).val) ∧
    ((y i).val=(y j).val ∨ resolved H t c (V+(y i).val) (finFunctionFinEquiv (u 2)).val=
      resolved H t c (V+(y j).val) (finFunctionFinEquiv (u 3)).val))↔
    ((x i=x j ∨ (p (.inl (x i))).getD (u 0)=(p (.inl (x j))).getD (u 1)) ∧
      (y i=y j ∨ (p (.inr (y i))).getD (u 2)=(p (.inr (y j))).getD (u 3)))
  dsimp only [H,p] at *
  rw [←l,←r,←b,←d]
  exact and_congr (or_congr Fin.val_inj (same ..)) (or_congr Fin.val_inj (same ..))

end Paper7.NativeGraphTrial
#print axioms Paper7.NativeGraphTrial.sample_flags

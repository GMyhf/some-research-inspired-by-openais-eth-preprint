import Paper7.MainLayoutSelection
import Paper7.MainLayoutAssembly

/-! Layout existence and numerical bounds for actual scope occurrences.
This statement also covers factors of empty scope and repeated incidences.
The explicit tail is computed by MainLayoutTail. -/

namespace Paper7.MainLayout
open scoped BigOperators

variable {T V F:Type} [Fintype T] [DecidableEq T] [Nonempty T]
variable [Fintype V] [DecidableEq V] [Nonempty V] [Fintype F] [DecidableEq F]
variable {I:F→Type} [∀f,Fintype (I f)] [Nonempty (Σf,I f)]
variable (v:(Σf,I f)→V) (r:ℕ) [NeZero r]

theorem scope_packing (b w:ℕ) (positive:0<b+w)
    (hv:∀x,Fintype.card {j:(Σf,I f) // v j=x}≤b)
    (hf:∀x,Fintype.card {j:(Σf,I f) // j.1=x}≤w)
    (bins:2*(b+w)*(Fintype.card (Label T (Fin r)))^2≤Fintype.card (Σf,I f))
    (groups:2*Fintype.card T*r^2≤Fintype.card V) :
    ∃ (h:ℕ) (P:Packing T (Fin r) V (Σf,I f) F (Fin h) v Sigma.fst),
      h*Fintype.card (Label T (Fin r))≤2*Fintype.card (Σf,I f) ∧
      (∀t g,r*P.size t g≤2*Fintype.card V) ∧
      (∀g,IsEmpty (I g)→∀t,P.facLabel g t=0) := by
  classical
  obtain ⟨a,d,empty,cap,small⟩ := balanced_labels (A := Fin r) v Sigma.fst b w positive hv hf bins (by simpa using groups)
  let h := (2*Fintype.card (Σf,I f))/Fintype.card (Label T (Fin r))
  have enough (u:Label T (Fin r)) : multiplicity v Sigma.fst a d u≤h := by
    apply (Nat.le_div_iff_mul_le Fintype.card_pos).mpr
    simpa only [Nat.mul_comm] using cap u
  refine ⟨h,fromLabels v Sigma.fst a d h enough,Nat.div_mul_le_self ..,fun t g => ?_,fun g absent t => ?_⟩
  · simpa [Packing.size,fromLabels,Packing.Location] using small t g
  · apply empty
    rintro ⟨f,i⟩ e
    change f=g at e
    subst f
    exact absent.false i

omit [Nonempty T] [Nonempty V] [DecidableEq F] [Nonempty (Σf,I f)] [NeZero r] in
theorem dimension_budget {h b lo k:ℕ} (p:ℚ) (hp:0≤p) (hb:0<b)
    (P:Packing T (Fin r) V (Σf,I f) F (Fin h) v Sigma.fst)
    (allowed:h*Fintype.card (Label T (Fin r))≤2*Fintype.card (Σf,I f))
    (occ:Fintype.card (Σf,I f)≤b*Fintype.card V)
    (tail:(r:ℚ)*b*binomialTail (Fintype.card T) r lo k≤p*Fintype.card (Label T (Fin r))) (t:T) :
    (↑(∑g,(P.layout lo k t).count g):ℚ) ≤2*p*Fintype.card V := by
  rw [P.dimension]
  push_cast
  have cap : (h:ℚ)*Fintype.card (Label T (Fin r))≤2*Fintype.card (Σf,I f) := by exact_mod_cast allowed
  have count : (Fintype.card (Σf,I f):ℚ)≤b*Fintype.card V := by exact_mod_cast occ
  have b0 : (0:ℚ)<b := by exact_mod_cast hb
  apply (mul_le_mul_iff_left₀ b0).mp
  calc
    _ = (h:ℚ)*((r:ℚ)*b*binomialTail (Fintype.card T) r lo k) := by ring
    _ ≤ h*(p*Fintype.card (Label T (Fin r))) := mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg _)
    _ = p*(h*Fintype.card (Label T (Fin r))) := by ring
    _ ≤ p*(2*Fintype.card (Σf,I f)) := mul_le_mul_of_nonneg_left cap hp
    _ ≤ p*(2*(b*Fintype.card V)) := mul_le_mul_of_nonneg_left (by linarith) hp
    _ = _ := by ring

end Paper7.MainLayout

#print axioms Paper7.MainLayout.scope_packing
#print axioms Paper7.MainLayout.dimension_budget

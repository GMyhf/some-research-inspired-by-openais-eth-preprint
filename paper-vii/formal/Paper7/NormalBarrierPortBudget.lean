import Paper7.NormalBarrierWiring

/-! Charge genuine incidences of the two-ended host, with multiplicity
for the two ends of a loop.  An old site keeps at most its former
degree. Each tap has three ports, and each block has at most 3b. -/

noncomputable section
namespace Paper7.NormalBarrier.BitPath
open Fingerprint StatePath
attribute [local instance] Classical.decEq
variable {E S:Type*} [Fintype E] {w b:ℕ}

def ports {A T:Type*} [Fintype A] (ends:A→Bool→T) (s:T) :=
  Finset.univ.filter (fun p:A×Bool => ends p.1 p.2=s)

def redirect (H:Host E S w) (a:E×Bool) : Edge E w (groups w b) b×Bool :=
  if a.2 then ((wireAt H a.1).elim (old a.1) stub,true) else (old a.1,false)

def cover (H:Host E S w) : Site S w (groups w b)→Finset (Edge E w (groups w b) b×Bool)
  | .inl s => (ports H.endpt s).image (redirect H)
  | .inr (.inl i) => {(old (H.wire i),true),(stub i,false),(copy i,false)}
  | .inr (.inr (.inl j)) => (members j).image (fun i => (copy i,true)) ∪
      Finset.univ.image (fun h:Fin b => (bundle j.castSucc h,true)) ∪
      Finset.univ.image (fun h:Fin b => (bundle j.succ h,false))
  | .inr (.inr (.inr false)) => Finset.univ.image (fun h:Fin b => (bundle 0 h,false))
  | .inr (.inr (.inr true)) => Finset.univ.image (fun h:Fin b => (bundle (Fin.last _) h,true))

theorem cover_endpoint (H:Host E S w) (distinct:Function.Injective H.wire) (a:Edge E w (groups w b) b) (side:Bool) :
    (a,side)∈cover H (endpoint H a side) := by
  rcases a with a|i|i|⟨j,h⟩
  · cases side with
    | false => exact Finset.mem_image.mpr ⟨(a,false),by simp [ports],rfl⟩
    | true =>
      cases eq:wireAt H a with
      | none =>
        simp only [endpoint,eq,Option.elim_none,cover]
        exact Finset.mem_image.mpr ⟨(a,true),by simp [ports],by simp [redirect,eq]⟩
      | some i => simp [endpoint,eq,cover,wireAt_sound H eq]
  · cases side with
    | false => simp [endpoint,cover]
    | true => exact Finset.mem_image.mpr ⟨(H.wire i,true),by simp [ports],by simp [redirect,wireAt_named H distinct]⟩
  · cases side with
    | false => simp [endpoint,cover]
    | true =>
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨i,by simp [members],rfl⟩
  · cases side with
    | false =>
      by_cases hj:0<j.val
      · let k:Fin (groups w b) := ⟨j.val-1,by omega⟩
        have eq : k.succ=j := Fin.ext (by dsimp [k]; omega)
        rw [←eq]
        simp only [endpoint,before_succ,cover]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ h))
      · have eq : j=0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        subst j; simpa only [endpoint,before_zero,cover] using
          (Finset.mem_image_of_mem (fun h:Fin b => (bundle (E := E) (w := w) (m := groups w b) 0 h,false)) (Finset.mem_univ h))
    | true =>
      by_cases hj:j.val<groups w b
      · let k:Fin (groups w b) := ⟨j.val,hj⟩
        have eq : k.castSucc=j := Fin.ext rfl
        rw [←eq]
        simp only [endpoint,after_cast,cover]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ h)))
      · have eq : j=Fin.last _ := Fin.ext (by simp only [Fin.val_last]; omega)
        subst j; simpa only [endpoint,after_last,cover] using
          (Finset.mem_image_of_mem (fun h:Fin b => (bundle (E := E) (w := w) (Fin.last (groups w b)) h,true)) (Finset.mem_univ h))

theorem degree_bound (H:Host E S w) (distinct:Function.Injective H.wire) (pos:0<b) (Δ:ℕ)
    (budget:∀s,(ports H.endpt s).card≤Δ) (s:Site S w (groups w b)) :
    (ports (endpoint (b := b) H) s).card≤max Δ (3*b) := by
  have actual : ports (endpoint (b := b) H) s⊆cover H s := by
    intro a ha
    obtain ⟨a,side⟩ := a
    have endEq : endpoint H a side=s := by simpa [ports] using ha
    rw [←endEq]; exact cover_endpoint H distinct a side
  apply (Finset.card_le_card actual).trans
  rcases s with s|i|j|side
  · exact (Finset.card_image_le.trans (budget s)).trans (Nat.le_max_left ..)
  · have three : (cover (b := b) H (tap i)).card≤3 := by
      unfold cover
      calc
        _ ≤ _ := Finset.card_insert_le _ _
        _ ≤ _ := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = _ := by simp
    exact (three.trans (by omega : 3≤3*b)).trans (Nat.le_max_right ..)
  · let first := (members j).image (fun i => (copy (E := E) (b := b) (m := groups w b) i,true))
    let sin := Finset.univ.image (fun h:Fin b => (bundle (E := E) (w := w) j.castSucc h,true))
    let sout := Finset.univ.image (fun h:Fin b => (bundle (E := E) (w := w) j.succ h,false))
    have h₁ : first.card≤b := Finset.card_image_le.trans (block_size pos j)
    have h₂ : sin.card≤b := Finset.card_image_le.trans_eq (by simp)
    have h₃ : sout.card≤b := Finset.card_image_le.trans_eq (by simp)
    have h₄ := Finset.card_union_le first sin
    have h₅ := Finset.card_union_le (first∪sin) sout
    change ((first∪sin)∪sout).card≤_
    exact (by omega : ((first∪sin)∪sout).card≤3*b).trans (Nat.le_max_right ..)
  · cases side <;> apply Finset.card_image_le.trans <;> simp <;> omega

end Paper7.NormalBarrier.BitPath

#print axioms Paper7.NormalBarrier.BitPath.degree_bound

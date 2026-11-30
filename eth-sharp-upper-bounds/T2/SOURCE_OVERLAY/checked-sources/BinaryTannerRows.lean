import BinaryTannerDistance

namespace ETHSharpOuter.BinaryTanner
open scoped BigOperators

section
variable {R V P C : Type*}
variable [Fintype V] [Fintype P] [DecidableEq V]

/-- Every concrete left/right Tanner parity row, keeping parallel ports distinct. -/
def actualRows (G : PortGraph V P) (Q : R → P → Bool) :
    ((V × R) ⊕ (V × R)) → V × P → Bool
  | .inl (v,r),e => decide (e.1=v) && Q r e.2
  | .inr (v,r),e => decide ((G.rotation e).1=v) && Q r (G.rotation e).2

private def activeLeftEquiv (Q : R → P → Bool) (w : V × P → Bool) (v : V) (r : R) :
    {e : V × P // (decide (e.1=v) && Q r e.2 && w e) = true} ≃
      {p : P // (Q r p && w (v,p)) = true} where
  toFun e := ⟨e.val.2,by
    have h := e.property
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rcases e with ⟨⟨u,p⟩,he⟩
    change (u=v ∧ Q r p=true) ∧ w (u,p)=true at h
    simp [←h.1.1,h.1.2,h.2]⟩
  invFun p := ⟨(v,p.val),by
    have h := p.property
    simp [h]⟩
  left_inv e := by
    have h := e.property
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rcases e with ⟨⟨u,p⟩,he⟩
    apply Subtype.ext
    exact Prod.ext h.1.1.symm rfl
  right_inv _ := rfl

private def activeRightEquiv (G : PortGraph V P) (Q : R → P → Bool)
    (w : V × P → Bool) (v : V) (r : R) :
    {e : V × P // (decide ((G.rotation e).1=v) && Q r (G.rotation e).2 && w e) = true} ≃
      {p : P // (Q r p && w (G.rotation.symm (v,p))) = true} :=
  (Equiv.subtypeEquiv G.rotation (by intro e; simp)).trans
    (activeLeftEquiv Q (fun e => w (G.rotation.symm e)) v r)

theorem actualRows_codeword_iff (G : PortGraph V P) (Q : R → P → Bool)
    (w : V × P → Bool) :
    IsCodeword (actualRows G Q) w ↔ G.IsTannerCodeword Q w := by
  have hl (v : V) (r : R) :
      ((Finset.univ.filter fun c => actualRows G Q (.inl (v,r)) c && w c)).card =
        ((Finset.univ.filter fun p => Q r p && PortGraph.leftWord w v p)).card := by
    rw [←Fintype.card_subtype, ←Fintype.card_subtype]
    exact Fintype.card_congr (activeLeftEquiv Q w v r)
  have hr (v : V) (r : R) :
      ((Finset.univ.filter fun c => actualRows G Q (.inr (v,r)) c && w c)).card =
        ((Finset.univ.filter fun p => Q r p && G.rightWord w v p)).card := by
    rw [←Fintype.card_subtype, ←Fintype.card_subtype]
    exact Fintype.card_congr (activeRightEquiv G Q w v r)
  constructor
  · intro H
    exact ⟨fun v r => hl v r ▸ H (.inl (v,r)),
      fun v r => hr v r ▸ H (.inr (v,r))⟩
  · intro H s
    rcases s with ⟨v,r⟩ | ⟨v,r⟩
    · exact (hl v r).symm ▸ H.1 v r
    · exact (hr v r).symm ▸ H.2 v r

theorem actualRows_weight_bound (G : PortGraph V P) (Q : R → P → Bool)
    (r : (V × R) ⊕ (V × R)) : weight (actualRows G Q r) ≤ Fintype.card P := by
  let ones : V × P → Bool := fun _ => true
  rcases r with ⟨v,r⟩ | ⟨v,r⟩
  · have e := Fintype.card_congr (activeLeftEquiv Q ones v r)
    rw [Fintype.card_subtype,Fintype.card_subtype] at e
    have le_ := Fintype.card_subtype_le (fun p : P => Q r p = true)
    rw [Fintype.card_subtype] at le_
    exact (by simpa [weight,support,actualRows,ones] using e : weight (actualRows G Q (.inl (v,r))) = _).trans_le le_
  · have e := Fintype.card_congr (activeRightEquiv G Q ones v r)
    rw [Fintype.card_subtype,Fintype.card_subtype] at e
    have le_ := Fintype.card_subtype_le (fun p : P => Q r p = true)
    rw [Fintype.card_subtype] at le_
    exact (by simpa [weight,support,actualRows,ones] using e : weight (actualRows G Q (.inr (v,r))) = _).trans_le le_

end
#print axioms actualRows_codeword_iff
#print axioms actualRows_weight_bound
end ETHSharpOuter.BinaryTanner

import Paper7.AlgebraWordFactors

/-! A printed bound for every ordered pair of full source words
implies the required full-word population on the subset of real
physical permission pins. -/

namespace Paper7.CellOwnership
open Finset HeavyWords SourceUnions
open scoped Classical BigOperators
variable {E P W:Type} [Fintype E] [Fintype P] [Fintype W] [DecidableEq W]

theorem projection (pin:P ↪ E) (cell:E→W×W) (word:P→W)
    (actual:∀p,word p=(cell (pin p)).1) (w:W):
    size word w≤∑z,size cell (w,z):=by
  let f:{p:P // word p=w} ↪ Σz:W,{e:E //cell e=(w,z)}:=
    {toFun:=fun p=>⟨(cell (pin p.val)).2,⟨pin p.val,Prod.ext ((actual _).symm.trans p.property) rfl⟩⟩
     inj':=by intro p q eq;exact Subtype.ext (pin.injective (congrArg (fun z:Σj:W,{e:E //cell e=(w,j)}=>z.2.val) eq))}
  have h:=Fintype.card_le_of_embedding f
  rwa [Fintype.card_sigma] at h

theorem marginal [Nonempty W] (pin:P ↪ E) (cell:E→W×W) (word:P→W) (actual:∀p,word p=(cell (pin p)).1)
    (M:ℕ) (printed:∀w z,(Fintype.card W)^2*size cell (w,z)≤2*M) (w:W):
    Fintype.card W*size word w≤2*M:=by
  let d:=Fintype.card W
  have bound:=Nat.mul_le_mul_left (d^2) (projection pin cell word actual w)
  rw [mul_sum] at bound
  have sum:=sum_le_sum (s:=univ) (fun z _=>printed w z)
  have h:=bound.trans sum
  simp only [sum_const,card_univ,nsmul_eq_mul] at h
  apply Nat.le_of_mul_le_mul_left (c:=d) _ Fintype.card_pos
  simpa only [d,pow_two,Nat.mul_assoc] using h

variable {A:Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {N K u:ℕ}

theorem source [Nonempty (Fin K)] (pin:CopyCuts.Port N K ↪ E) (cell:E→Word u A×Word u A)
    (word:CopyCuts.Port N K→Word u A) (actual:∀p,word p=(cell (pin p)).1) (M C:ℕ)
    (printed:∀w z,(Fintype.card A^(u+1))^2*size cell (w,z)≤2*M)
    (density:2*M≤C*Fintype.card (CopyCuts.Port N K)) (orbit:4*C<3*Fintype.card A) (room:128*Fintype.card A^(u+1)≤N):
    ∃s:WordRestriction.Source N (N/(128*Fintype.card A^(u+1))) K u A,∀p,
      word (WordRestriction.pin s p)=s.words p.2:=by
  have c:Fintype.card (Word u A)=Fintype.card A^(u+1):=by simp [Word]
  apply WordRestriction.common word C _ orbit room
  intro w
  have m:=marginal pin cell word actual M (fun v z=>by rw [c];exact printed v z) w
  rw [c] at m;exact m.trans density

#print axioms projection
#print axioms marginal
#print axioms source
end Paper7.CellOwnership

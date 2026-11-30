import Paper7.FinitePrecisionDiagonalCNF
import Paper7.AlgebraCanonicalRanks

/-! Every independently pinned query, as a natural count and as a
matrix over an arbitrary truncated coefficient word ring. -/

namespace Paper7.DiagonalCNF
open DefinitionalCNF AlgebraCapacity Filtered CanonicalLift
open scoped BigOperators Matrix Classical
variable {m:ℕ}

def onFiber (A:Type) : {s:Unit⊕A // tag s=true}≃A where
  toFun s:=match s with | ⟨.inr a,_⟩=>a
  invFun a:=⟨.inr a,rfl⟩
  left_inv s:=by rcases s with ⟨(_|_),h⟩ <;> first | rfl | contradiction
  right_inv _:=rfl

def offFiber (A:Type) : {s:Unit⊕A // tag s=false}≃Unit where
  toFun _:=()
  invFun _:=⟨.inl (),rfl⟩
  left_inv s:=by rcases s with ⟨(_|_),h⟩ <;> first | rfl | contradiction
  right_inv _:=rfl

theorem tag_read (a b:Fin m→ℕ) (z:Var a b→Bool) (i:Fin m) :
    tag (read a b z i)=z (left a b i) := by cases h:z (left a b i) <;> simp [read,tag,h]

def pinnedModels (a b:Fin m→ℕ) (x:Fin m→Bool) :
    {z // Holds (pinned a b x x) z}≃ ((i:Fin m)→{s:Unit⊕(Aux a b i→Bool)//tag s=x i}) where
  toFun z i:=⟨read a b z.val i,(tag_read _ _ _ _).trans (((pins_iff _ _ _ _ _).mp z.2).2.1 i)⟩
  invFun f:=⟨draw a b (fun i=>(f i).val),(pins_iff _ _ _ _ _).mpr
    ⟨draw_holds _ _ _,fun i=>(f i).2,fun i=>(f i).2⟩⟩
  left_inv z:=Subtype.ext (reconstruct _ _ _ ((pins_iff _ _ _ _ _).mp z.2).1)
  right_inv f:=by funext i;apply Subtype.ext;exact congrFun (read_draw a b (fun i=>(f i).val)) i

def weight (a b:Fin m→ℕ) (x:Fin m→Bool) := ∑i,if x i then a i+b i else 0

theorem pinned_count (a b:Fin m→ℕ) (x y:Fin m→Bool) :
    Nat.card {z // Holds (pinned a b x y) z}=if x=y then 2^weight a b x else 0 := by
  classical
  by_cases he:x=y
  · subst y
    rw [if_pos (Eq.refl x)]
    rw [Nat.card_congr (pinnedModels a b x),Nat.card_eq_fintype_card,Fintype.card_pi]
    have loc (i:Fin m) : Fintype.card {s:Unit⊕(Aux a b i→Bool)//tag s=x i} =
        2^(if x i then a i+b i else 0) := by
      cases x i
      · rw [Fintype.card_congr (offFiber _)];simp
      · rw [Fintype.card_congr (onFiber _)];simp [Aux]
    simp_rw [loc]
    unfold weight
    rw [Finset.prod_pow_eq_pow_sum]
  · rw [if_neg he]
    letI : IsEmpty {z // Holds (pinned a b x y) z}:=⟨fun z=>by
      obtain ⟨h,l,r⟩:=(pins_iff _ _ _ _ _).mp z.2
      exact he (funext (fun i=>(l i).symm.trans (((full_iff _ _ _).mp h i).1.trans (r i))))⟩
    simp

noncomputable def tested {n:ℕ} (R:Type*) [CommRing R] (a b:Fin m→ℕ) (e:Fin n≃(Fin m→Bool)) :
    Matrix (Fin n) (Fin n) R :=fun i j=>(Nat.card {z//Holds (pinned a b (e i) (e j)) z}:R)

theorem tested_diagonal {n:ℕ} (R:Type*) [CommRing R] (a b:Fin m→ℕ) (e:Fin n≃(Fin m→Bool)) :
    tested R a b e=Matrix.diagonal (fun i=>(2:R)^weight a b (e i)) := by
  classical
  ext i j
  change (Nat.card {z//Holds (pinned a b (e i) (e j)) z}:R)=_
  rw [pinned_count]
  by_cases h:i=j <;> simp [Matrix.diagonal,h]

theorem observed_width {n p:ℕ} {R K:Type*} [CommRing R] [Field K] (w:CoefficientWord R K p)
    (a b:Fin m→ℕ) (e:Fin n≃(Fin m→Bool)) : IsLeast {k|Factors (tested R a b e) k}
      (Nat.card {x:Fin m→Bool // weight a b x<p}) := by
  classical
  letI:=principal_of_field_quotient 2 w.red w.onto w.kernel p w.truncates
  rw [tested_diagonal]
  have h:=diagonal_least w.red (coefficient_detect w) (fun i=>(2:R)^weight a b (e i))
  have cards : Nat.card {i:Fin n //(2:R)^weight a b (e i)≠0}=
      Nat.card {x:Fin m→Bool//weight a b x<p}:=Nat.card_congr (e.subtypeEquiv (fun i=>coefficient_visible w (weight a b (e i))))
  rwa [←cards]

#print axioms pinned_count
#print axioms tested_diagonal
#print axioms observed_width
end Paper7.DiagonalCNF

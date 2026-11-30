import Paper7.AlgebraRouteBias

/-! Full-word density and balanced unions of native symbols on a surviving
set of at least 99 percent of the real physical owners. -/

namespace Paper7.PermissionConditionalWords

open Finset SourceUnions MainAverage WordMoments HeavyWords RouteBias
open scoped BigOperators Classical

variable {E A B W : Type} [Fintype E] [DecidableEq W]

theorem fiber (S : Finset E) (word : E→W) (w : W) :
    size (fun e : S => word e.val) w ≤ size word w := by
  let put (e : {e : S // word e.val=w}) : {x : E // word x=w} := ⟨e.val.val,e.property⟩
  exact Fintype.card_le_of_injective put (fun x y h => Subtype.ext (Subtype.ext (congrArg (fun a : {x:E // word x=w}=>a.val) h)))

variable [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {u v : ℕ} (S : Finset E) [Nonempty S]

omit [Nonempty A] [Nonempty S] in
theorem joint_bound {c C : ℕ} (word : E→Word u A)
    (large : 99*Fintype.card E ≤ 100*S.card) (cap : ∀ w, Fintype.card A^(u+1)*size word w ≤ c*Fintype.card E)
    (adjust : 100*c ≤ 99*C) (w : Word u A) :
    Fintype.card A^(u+1)*size (fun e : S=>word e.val) w ≤ C*S.card := by
  have x := (Nat.mul_le_mul_left (Fintype.card A^(u+1)) (fiber S word w)).trans (cap w)
  have one := Nat.mul_le_mul_right (Fintype.card E) adjust
  have two := Nat.mul_le_mul_left C large
  apply Nat.le_of_mul_le_mul_left (c:=100) _ (by decide)
  calc
    _ ≤ 100*(c*Fintype.card E) := Nat.mul_le_mul_left 100 x
    _ = (100*c)*Fintype.card E := by ring
    _ ≤ (99*C)*Fintype.card E := one
    _ = C*(99*Fintype.card E) := by ring
    _ ≤ C*(100*S.card) := two
    _ = _ := by ring

theorem limited (word : E→Word u A) (c : ℕ) (large : 99*Fintype.card E ≤ 100*S.card)
    (cap : ∀ w, Fintype.card A^(u+1)*size word w ≤ c*Fintype.card E)
    (many : 1000*c ≤ 891*Fintype.card A) :
    ∃ U : Fin (u+1)→Finset A, ∀ i, (1:ℚ)/10 ≤ mean (fun e:S=>one (color word U i e.val)) ∧
      mean (fun e:S=>one (color word U i e.val)) ≤ 9/10 := by
  have bound (i : Fin (u+1)) (a : A) : 10*size (fun e:S=>word e.val i) a ≤ 9*Fintype.card S := by
    have h := (Nat.mul_le_mul_left (Fintype.card A) (fiber S (fun e=>word e i) a)).trans
      (CoordinateMass.coordinate word _ cap i a)
    have left := Nat.mul_le_mul_left 1000 h
    have s1 := Nat.mul_le_mul_right (Fintype.card E) many
    have s2 := Nat.mul_le_mul_left (9*Fintype.card A) large
    rw [Fintype.card_coe]
    apply Nat.le_of_mul_le_mul_left (c:=100*Fintype.card A) _ (Nat.mul_pos (by decide) Fintype.card_pos)
    calc
      _ = 1000*(Fintype.card A*size (fun e:S=>word e.val i) a) := by ring
      _ ≤ 1000*(c*Fintype.card E) := left
      _ = (1000*c)*Fintype.card E := by ring
      _ ≤ (891*Fintype.card A)*Fintype.card E := s1
      _ = (9*Fintype.card A)*(99*Fintype.card E) := by ring
      _ ≤ (9*Fintype.card A)*(100*S.card) := s2
      _ = _ := by ring
  choose U h using fun i => RouteBias.balance (fun e:S=>word e.val i) (bound i)
  exact ⟨U,h⟩

theorem joined (x:E→Word u A) (y:E→Word v B)
    (large : 99*Fintype.card E ≤ 100*S.card)
    (capL : ∀ w, Fintype.card A^(u+1)*size x w ≤ 19*Fintype.card E)
    (capR : ∀ w, Fintype.card B^(v+1)*size y w ≤ 37*Fintype.card E)
    (manyA : 22≤Fintype.card A) (manyB : 43≤Fintype.card B) :
    ∃ U : Fin (u+1)→Finset A, ∃ V : Fin (v+1)→Finset B, ∃ b : S→ℚ,
      (∀ p, |b p|≤1) ∧ ∀ q, 3*CommonBias.scale (RouteBias.width q)/1600 ≤
        |mean (fun e:S=>b e*PairBias.centered (fun z:S=>cut x y U V q z.val) e)| := by
  obtain ⟨U,bL⟩ := limited S x 19 large capL (by omega)
  obtain ⟨V,bR⟩ := limited S y 37 large capR (by omega)
  let L (i : Fin (u+1)) (a : A) := decide (a∈U i)
  let R (i : Fin (v+1)) (a : B) := decide (a∈V i)
  have l (w) : Fintype.card (Fin (u+1)→A)*size (fun p:S=>x p.val) w ≤ 38*Fintype.card S := by
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using joint_bound S x large capL (by decide : 100*19≤99*38) w
  have r (w) : Fintype.card (Fin (v+1)→B)*size (fun p:S=>y p.val) w ≤ 38*Fintype.card S := by
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using joint_bound S y large capR (by decide : 100*37≤99*38) w
  obtain ⟨b,bb,l',r'⟩ := CommonBias.simultaneous (fun p:S=>x p.val) (fun p:S=>y p.val) L R l r
    (fun i=>(bL i).1) (fun i=>(bL i).2) (fun i=>(bR i).1) (fun i=>(bR i).2)
  refine ⟨U,V,b,bb,fun q=>?_⟩
  cases q with
  | inl i => simpa only [Fintype.card_fin] using l' i
  | inr i => simpa only [Fintype.card_fin] using r' i

#print axioms fiber
#print axioms limited
#print axioms joined

end Paper7.PermissionConditionalWords

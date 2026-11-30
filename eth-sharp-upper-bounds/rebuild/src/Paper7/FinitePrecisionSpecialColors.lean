import Paper7.FinitePrecisionSlotTensor

/-! Two incompatible baseline colors isolate the ordinary
independent-edge tensor, even over a field of characteristic two. -/

namespace Paper7.ProductContraction

open scoped BigOperators
open MvPolynomial

variable {E V L U A R J : Type} [DecidableEq J] [Fintype J] [DecidableEq A] [CommRing R]

def ordinary (ρ : J→A) : J→Bool⊕A := fun i=>.inr (ρ i)

def special (c : Bool) : J→Bool⊕A := fun _=>.inl c

def contrastTable (c : Bool) (ρ : J→A) (z : J→Bool⊕A) : R :=
  pin R (ordinary ρ) z-pin R (special c) z

omit [DecidableEq J] in
private theorem possible (c : Bool) (ρ : J→A) (z : J→Bool⊕A) (hh : contrastTable (R:=R) c ρ z≠0) :
    z=ordinary ρ ∨ z=special c := by
  by_contra! he
  exact hh (by simp [contrastTable,pin,he.1,he.2])

omit [DecidableEq J] in
private theorem ordinary_entry (c : Bool) (ρ : J→A) (hJ : Nonempty J) :
    contrastTable (R:=R) c ρ (ordinary ρ)=1 := by
  have hn : ordinary ρ≠special c := by
    intro he;obtain ⟨i⟩ := hJ;exact Sum.noConfusion (congrFun he i)
  simp [contrastTable,pin,hn]

variable [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L] [Fintype U] [DecidableEq U] [Fintype A]

omit [DecidableEq E] [Fintype A] in
private theorem ordinary_side [Fintype V] [DecidableEq V] (k : E→V)
    (ρ : ∀v,Ports k v→A) (c : Bool) (hk : ∀v,Nonempty (Ports k v)) :
    sideValue k (fun v=>contrastTable (R:=R) c (ρ v)) (ordinary (assignment k ρ))=1 := by
  apply Finset.prod_eq_one
  intro v _
  have h : (fun i : Ports k v=>ordinary (assignment k ρ) i)=ordinary (ρ v) := by
    funext i;rcases i with ⟨i,rfl⟩;rfl
  rw [h]
  exact ordinary_entry c (ρ v) (hk v)

theorem contrast_partition (l : E→L) (u : E→U) (ρ : ∀v,Ports l v→A) (σ : ∀v,Ports u v→A)
    (hl : ∀v,Nonempty (Ports l v)) (hu : ∀v,Nonempty (Ports u v)) :
    partition l u (fun v=>contrastTable (R:=R) false (ρ v)) (fun v=>contrastTable true (σ v))=
      if assignment l ρ=assignment u σ then 1 else 0 := by
  classical
  let T (v:L) := contrastTable (R:=R) false (ρ v)
  let W (v:U) := contrastTable (R:=R) true (σ v)
  let y := ordinary (assignment l ρ)
  have necessity (x : E→Bool⊕A) (nz : sideValue l T x*sideValue u W x≠0) :
      x=y ∧ assignment l ρ=assignment u σ := by
    have Lp (e:E) : x e=Sum.inr (assignment l ρ e) ∨ x e=.inl false := by
      have hn : T (l e) (fun i=>x i)≠0 := by
        intro h;exact nz (by rw [sideValue,Finset.prod_eq_zero (Finset.mem_univ (l e)) h,zero_mul])
      rcases possible false (ρ (l e)) _ hn with h|h
      · exact Or.inl (congrFun h ⟨e,rfl⟩)
      · exact Or.inr (congrFun h ⟨e,rfl⟩)
    have Up (e:E) : x e=Sum.inr (assignment u σ e) ∨ x e=.inl true := by
      have hn : W (u e) (fun i=>x i)≠0 := by
        intro h;exact nz (by rw [show sideValue u W x=0 from
          Finset.prod_eq_zero (Finset.mem_univ (u e)) h,mul_zero])
      rcases possible true (σ (u e)) _ hn with h|h
      · exact Or.inl (congrFun h ⟨e,rfl⟩)
      · exact Or.inr (congrFun h ⟨e,rfl⟩)
    have h (e:E) : x e=Sum.inr (assignment l ρ e) ∧ assignment l ρ e=assignment u σ e := by
      rcases Lp e with hL|hL <;> rcases Up e with hU|hU
      · exact ⟨hL,Sum.inr.inj (hL.symm.trans hU)⟩
      all_goals have ht := hL.symm.trans hU;cases ht
    exact ⟨funext (fun e=>(h e).1),funext (fun e=>(h e).2)⟩
  by_cases good : assignment l ρ=assignment u σ
  · rw [if_pos good]
    change (∑x,sideValue l T x*sideValue u W x)=1
    rw [Finset.sum_eq_single y]
    · rw [show sideValue l T y=1 from ordinary_side l ρ false hl,
        show sideValue u W y=1 from (congrArg (fun a=>sideValue u W (ordinary a)) good).trans
          (ordinary_side u σ true hu),one_mul]
    · intro x _ hxy;exact by_contra fun hn=>hxy (necessity x hn).1
    · simp
  · rw [if_neg good];exact Finset.sum_eq_zero (fun x _=>by_contra fun hn=>good (necessity x hn).2)

theorem dense_contrast_tensor (l : E→L) (u : E→U) (b p : ℕ) (hb : 0<b)
    (hp : b*(Fintype.card L+Fintype.card U)+1≤p) (hl : ∀v,Nonempty (Ports l v))
    (hu : ∀v,Nonempty (Ports u v)) (ρ : ∀v,Ports l v→A) (σ : ∀v,Ports u v→A)
    (P V : MvPolynomial (RawPair l u (Bool⊕A)) ℤ)
    (tests : ∀ z : (L⊕U)→Bool,
      let base := rawValue l u (fun _=>dense (special false)) (fun _=>dense (special true))
      let alt := rawValue l u (fun v=>dense (ordinary (ρ v))) (fun v=>dense (ordinary (σ v)))
      let dir := fun i=>(2:ℤ)^b*(if z (blockOf l u i) then alt i else base i)
      (2:ℤ)^p∣eval dir P-eval dir (graphForm ℤ l u*V)) :
    let φ := Int.castRingHom (ZMod 2)
    let T := rawValue l u (fun v=>contrastTable (R:=ZMod 2) false (ρ v)) (fun v=>contrastTable true (σ v))
    slotValue (blockOf l u) T (MvPolynomial.map φ P)=
      (if assignment l ρ=assignment u σ then 1 else 0)*eval 0 (MvPolynomial.map φ V) := by
  let φ := Int.castRingHom (ZMod 2)
  have he := graph_contrast l u b p hb hp (fun _=>dense (special false)) (fun v=>dense (ordinary (ρ v)))
    (fun _=>dense (special true)) (fun v=>dense (ordinary (σ v))) P V tests
  dsimp only
  rw [←contrast_partition (R:=ZMod 2) l u ρ σ hl hu]
  simpa only [Int.coe_castRingHom,Int.cast_sub,dense_mod_two,contrastTable] using he

#print axioms contrast_partition
#print axioms dense_contrast_tensor

end Paper7.ProductContraction

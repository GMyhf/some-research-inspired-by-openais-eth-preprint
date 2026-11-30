import Paper7.CircuitEncodingCoordinates
import Paper7.FiniteThreshold

/-! A satisfying compact assignment may be lifted arbitrarily at each
declared primary input absent from the dictionary. The compact counter
enumerates only dense used-input words. -/

namespace Paper7.CircuitEncoding
open SharedCircuit FiniteThreshold
variable {w : ℕ}

def merge (D : List (Fin w)) (a : Fin D.length→Bool) (u : {i // i∉D}→Bool) (i : Fin w) :=
  if h : D.idxOf i<D.length then a ⟨D.idxOf i,h⟩ else u ⟨i,fun mem => h (List.idxOf_lt_length_iff.mpr mem)⟩

theorem merge_used (D : List (Fin w)) (unique : D.Nodup) (a : Fin D.length→Bool) (u : {i // i∉D}→Bool)
    (j : Fin D.length) : merge D a u (D.get j)=a j := by
  have h : D.idxOf (D.get j)<D.length := List.idxOf_lt_length_iff.mpr (D.get_mem j)
  rw [merge,dif_pos h]
  exact congrArg a (address_get D unique j)

theorem merge_unused (D : List (Fin w)) (a : Fin D.length→Bool) (u : {i // i∉D}→Bool) (i : {j // j∉D}) :
    merge D a u i.val=u i := by
  rw [merge,dif_neg (fun h => i.property (List.idxOf_lt_length_iff.mp h))]

theorem merge_parts (D : List (Fin w)) (x : Fin w→Bool) :
    merge D (x∘D.get) (fun i => x i.val)=x := by
  funext i
  by_cases h : D.idxOf i<D.length
  · rw [merge,dif_pos h]
    exact congrArg x (List.getElem_idxOf h)
  · rw [merge,dif_neg h]

abbrev accepting (c : Circuit (Fin w)) := {x : Fin w→Bool // c.eval x=true}

abbrev freeNames (c : Circuit (Fin w)) := {i : Fin w // i∉used c}

noncomputable def freeEquiv (c : Circuit (Fin w)) : accepting c ≃ accepting (compact c) × (freeNames c→Bool) where
  toFun x := (⟨x.val∘(used c).get,(compact_exact c x.val).2.2.trans x.property⟩,fun i => x.val i.val)
  invFun z :=
    let x := merge (used c) z.1.val z.2
    ⟨x,by
      rw [←(compact_exact c x).2.2]
      have all : x∘(used c).get=z.1.val := funext (merge_used (used c) (List.nodup_dedup _) z.1.val z.2)
      rw [all]; exact z.1.property⟩
  left_inv x := Subtype.ext (merge_parts _ x.val)
  right_inv z := Prod.ext (Subtype.ext (funext (merge_used (used c) (List.nodup_dedup _) z.1.val z.2)))
    (funext (merge_unused (used c) z.1.val z.2))

def usedEquiv (D : List (Fin w)) (unique : D.Nodup) : {i : Fin w // i∈D} ≃ Fin D.length where
  toFun i := address D i.val i.property
  invFun j := ⟨D.get j,D.get_mem j⟩
  left_inv i := Subtype.ext (decoded D i.val i.property)
  right_inv j := address_get D unique j

theorem unused_count (c : Circuit (Fin w)) : Nat.card (freeNames c)=w-(used c).length := by
  classical
  let D := used c
  change Nat.card {i : Fin w // i∉D}=_
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_fin,
    Fintype.card_congr (usedEquiv D (List.nodup_dedup _)),Fintype.card_fin]

theorem count_factor (c : Circuit (Fin w)) :
    Nat.card (accepting c)=Nat.card (accepting (compact c))*2^(w-(used c).length) := by
  rw [Nat.card_congr (freeEquiv c),Nat.card_prod,Nat.card_fun,unused_count,
    show Nat.card Bool=2 by rw [Nat.card_eq_fintype_card,Fintype.card_bool]]

theorem satisfiable_iff (c : Circuit (Fin w)) :
    (∃x,c.eval x=true) ↔ ∃y,(compact c).eval y=true := by
  constructor
  · rintro ⟨x,h⟩; exact ⟨_,(compact_exact c x).2.2.trans h⟩
  · rintro ⟨y,h⟩
    let z := (freeEquiv c).symm (⟨y,h⟩,fun _ => false)
    exact ⟨z.val,z.property⟩

end Paper7.CircuitEncoding
#print axioms Paper7.CircuitEncoding.count_factor
#print axioms Paper7.CircuitEncoding.satisfiable_iff

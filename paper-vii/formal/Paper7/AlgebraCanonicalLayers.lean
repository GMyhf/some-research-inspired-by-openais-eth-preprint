import Paper7.AlgebraCanonicalRanks
import Mathlib.Data.Fintype.Powerset

/-! Exact support-layer counts for the independent Smith indices of P5. -/

namespace Paper7.CanonicalLift

open scoped BigOperators Matrix

def support {N n : ℕ} (z : Fin n→Fin N) : Finset (Fin n) := Finset.univ.filter (fun i => (z i).val ≠ 0)

def price (h b n j : ℕ) := n*beta h b+j*(creation h b-beta h b)

abbrev Layer (n N j : ℕ) := {z : Fin n→Fin N // (support z).card=j}

private def put {N n : ℕ} [NeZero N] (s : Finset (Fin n)) (f : (i : s)→{v : Fin N // v.val≠0}) :
    Fin n→ Fin N := fun i => if hi : i∈s then (f ⟨i,hi⟩).val else 0

private theorem support_put {N n : ℕ} [NeZero N] (s : Finset (Fin n)) (f : (i : s)→{v : Fin N // v.val≠0}) :
    support (put s f)=s := by
  ext i
  by_cases h : i∈s <;> simp [support,put,h]; exact fun he => (f ⟨i,h⟩).2 (congrArg Fin.val he)

private def supportMap {N n j : ℕ} (z : Layer n N j) : {s : Finset (Fin n) // s.card=j} := ⟨support z.1,z.2⟩

private def fiberLabels {N n j : ℕ} [NeZero N] (s : {s : Finset (Fin n) // s.card=j}) :
    {z : Layer n N j // supportMap z = s} ≃ ((i : s.1)→{v : Fin N // v.val≠0}) where
  toFun z i := ⟨z.1.1 i.1,by
    have h : support z.1.1=s.1 := congrArg Subtype.val z.2
    have hi : i.1∈support z.1.1 := by rw [h]; exact i.2
    exact (Finset.mem_filter.mp hi).2⟩
  invFun f := ⟨⟨put s.1 f, (congrArg Finset.card (support_put _ _)).trans s.2⟩,Subtype.ext (support_put _ _)⟩
  left_inv z := by
    apply Subtype.ext; apply Subtype.ext; funext i
    have h : support z.1.1=s.1 := congrArg Subtype.val z.2
    by_cases hi : i∈s.1
    · simp [put,hi]
    · have hz : (z.1.1 i).val=0 := by
        by_contra h0; exact hi (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩)
      simpa [put,hi] using (Fin.ext hz).symm
  right_inv f := by funext i; apply Subtype.ext; simp [put,i.2]

theorem layer_card (n N j : ℕ) (hN : 0<N) :
    Nat.card (Layer n N j)=n.choose j*(N-1)^j := by
  classical
  letI : NeZero N := ⟨hN.ne'⟩
  let C := {s : Finset (Fin n) // s.card=j}
  have hc : Nat.card {v : Fin N // v.val≠0}=N-1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
    have hz : Fintype.card {i : Fin N // i.val=0}=1 := by
      let e : {i : Fin N // i.val=0} ≃ Unit :=
        { toFun := fun _ => (), invFun := fun _ => ⟨0,rfl⟩,
          left_inv := fun i => Subtype.ext (Fin.ext i.2.symm), right_inv := fun _ => rfl }
      rw [Fintype.card_congr e]; simp
    rw [hz,Fintype.card_fin]
  have hcard (s : C) : Nat.card {z : Layer n N j // supportMap z=s}=(N-1)^j := by
    rw [Nat.card_congr (fiberLabels s),Nat.card_fun,hc,Nat.card_eq_fintype_card,Fintype.card_coe,s.2]
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv (@supportMap N n j)),Nat.card_sigma]
  simp only [hcard,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_finset_len,Fintype.card_fin,Nat.cast_id]

theorem product_weight {R : Type*} [CommRing R] (h b n : ℕ) (z : Fin n→Fin (q h)) :
    (∏i, if (z i).val=0 then (2:R)^beta h b else -(2:R)^creation h b) =
      (-1:R)^(support z).card*(2:R)^price h b n (support z).card := by
  classical
  let heads := Finset.univ.filter (fun i => (z i).val=0)
  let tails := support z
  have hs : heads.card+tails.card=n := by
    have hh := Finset.filter_card_add_filter_neg_card_eq_card (s:=Finset.univ) (fun i => (z i).val=0)
    simpa [heads,tails,support] using hh
  have he : heads.card*beta h b+tails.card*creation h b=price h b n tails.card := by
    have hc : creation h b=beta h b+(creation h b-beta h b) := by dsimp [creation,beta]; omega
    change heads.card*beta h b+tails.card*creation h b=n*beta h b+tails.card*(creation h b-beta h b)
    conv_lhs => rw [hc, Nat.mul_add]
    have h₁ := congrArg (fun d => d*beta h b) hs
    simp only [Nat.add_mul] at h₁
    omega
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const]
  change ((2:R)^beta h b)^heads.card*(-(2:R)^creation h b)^tails.card = _
  rw [show -(2:R)^creation h b=(-1)*(2:R)^creation h b by ring,mul_pow,←pow_mul,←pow_mul]
  rw [show (2:R)^(beta h b*heads.card)*((-1)^tails.card*2^(creation h b*tails.card))=
      (-1)^tails.card*(2^(heads.card*beta h b)*2^(tails.card*creation h b)) by
        rw [Nat.mul_comm (beta h b),Nat.mul_comm (creation h b)]; ring,←pow_add,he]

#print axioms layer_card
#print axioms product_weight

end Paper7.CanonicalLift

import Paper7.AlgebraCycleCompletion

/-! The sharp accepting-rectangle bound uses actual Hamiltonian
completions, with a factorial of one fewer for each independent colour. -/

namespace Paper7.PositiveRectangles
open Finset TourSampling CycleCompletion
open scoped Classical BigOperators
variable {n:ℕ} (C:Arc n→Bool)

private theorem mix_edges {p q z:Cycle n} (eq:tails C p=tails C q)
    (ok:∀v,localData C true p (v,z.val v)=true ∨localData C false q (v,z.val v)=true)
    (v:V n) : z.val v=if v∈tails C p then p.val v else q.val v := by
  rcases ok v with hp|hq
  · have h:p.val v=z.val v ∧ C (v,z.val v)=true:=of_decide_eq_true hp
    have red:v∈tails C p:=mem_filter.mpr ⟨mem_univ _,h.1 ▸ h.2⟩
    rw [if_pos red];exact h.1.symm
  · have h:q.val v=z.val v ∧ C (v,z.val v)=false:=of_decide_eq_true hq
    have blue:v∉tails C p:=by
      rw [eq];intro hv
      have hd: C (v,q.val v)=true:=(mem_filter.mp hv).2
      rw [h.1,h.2] at hd;contradiction
    rw [if_neg blue];exact h.1.symm

private theorem counted_bound {X:Type} [Fintype X] [DecidableEq X] (D:Finset X) (a:X→X)
    (i:Fintype (Family D a)) (h:0<D.card) : @Fintype.card _ i≤(D.card-1).factorial := by
  refine le_trans ?_ (CycleCompletion.bound D a h)
  exact le_of_eq (congrArg (@Fintype.card _) (Subsingleton.elim _ _))

set_option maxHeartbeats 500000 in
theorem sharp_slice (s:Finset (Cycle n)) (k:ℕ) (lo:0<k) (hi:k<n+1)
    (sizes:∀p∈s,(tails C p).card=k)
    (rect:∀p∈s,∀q∈s,Accept (localData C true p) (localData C false q)) :
    s.card≤(k-1).factorial*(n+1-k-1).factorial := by
  classical
  by_cases non:s.Nonempty
  · obtain ⟨p₀,h₀⟩:=non
    let D:=tails C p₀
    have sz:D.card=k:=sizes _ h₀
    have cs:(Dᶜ:Finset (V n)).card=n+1-k:=by rw [card_compl,sz,Fintype.card_fin]
    have uniform (p:↥s):tails C p.val=D:=Subset.antisymm
      (mix_tails C (rect _ h₀ _ p.property)) (mix_tails C (rect _ p.property _ h₀))
    let r (p:↥s):Cycle n:=(rect p.val p.property p₀ h₀).choose
    let b (p:↥s):Cycle n:=(rect p₀ h₀ p.val p.property).choose
    have red (p:↥s) (v:V n):(r p).val v=if v∈D then p.val.val v else p₀.val v:=by
      have h:=mix_edges C (z:=r p) (uniform p) (rect _ p.property _ h₀).choose_spec v
      rwa [uniform p] at h
    have blue (p:↥s) (v:V n):(b p).val v=if v∈D then p₀.val v else p.val.val v:=
      mix_edges C (z:=b p) (uniform p).symm (rect _ h₀ _ p.property).choose_spec v
    let distribute (p:↥s):Family D p₀.val × Family (Dᶜ:Finset (V n)) p₀.val:=
      (⟨r p,fun v hv=>by rw [red,if_neg hv]⟩,
       ⟨b p,fun v hv=>by rw [blue,if_pos (by simpa using hv)]⟩)
    have inject:Function.Injective distribute:=by
      intro p q eq
      apply Subtype.ext;apply Subtype.ext;apply Equiv.ext;intro v
      by_cases hv:v∈D
      · have h:=congrArg (fun t:Family D p₀.val × Family (Dᶜ:Finset (V n)) p₀.val=>t.1.val.val v) eq
        change (r p).val v=(r q).val v at h
        simpa only [red,if_pos hv] using h
      · have h:=congrArg (fun t:Family D p₀.val × Family (Dᶜ:Finset (V n)) p₀.val=>t.2.val.val v) eq
        change (b p).val v=(b q).val v at h
        simpa only [blue,if_neg hv] using h
    have u:=Fintype.card_le_of_injective distribute inject
    rw [Fintype.card_coe,Fintype.card_prod] at u
    have hd:0<D.card:=by rw [sz];exact lo
    have hc:0<(Dᶜ:Finset (V n)).card:=by rw [cs];omega
    apply u.trans
    apply Nat.mul_le_mul
    · exact (counted_bound D p₀.val _ hd).trans_eq (congrArg (fun b=>(b-1).factorial) sz)
    · exact (counted_bound Dᶜ p₀.val _ hc).trans_eq (congrArg (fun b=>(b-1).factorial) cs)
  · simp [not_nonempty_iff_eq_empty.mp non]

#print axioms sharp_slice
end Paper7.PositiveRectangles

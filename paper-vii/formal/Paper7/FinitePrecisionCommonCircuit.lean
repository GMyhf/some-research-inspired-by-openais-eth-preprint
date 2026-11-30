import Paper7.FinitePrecisionLowControl

/-! Common-path finite-precision compilation from the actual low-digit
controlled program on the full arbitrary-degree digit simplex. -/

namespace Paper7.LowControl

open scoped BigOperators
open MvPolynomial RadixGrid
open DivisionElimination (Output)

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

noncomputable abbrev lowerProjection (π : R) (b p : ℕ) (h : b≤p) :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π h))

/-- One executed control program. All branching, address and payload
choices may inspect the b low digits of the inputs and existing registers.
At the stipulated precision the actual zero-input trace produces the
required residue component within an explicit shared gate budget. -/
theorem low_control_component {n q : ℕ} {B : Type*} (hq : 1<q)
    (π : R) (hπ0 : π≠0) (hπ : IsLocalRing.residue R π=0)
    (hgen : ∀z, IsLocalRing.residue R z=0 → π∣z)
    (digit : Fin q→R) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun r => IsLocalRing.residue R (digit r)))
    (b d p : ℕ) (hb : 0<b) (hbp : b≤p) (hp : b*d+factorialLoss q d+1≤p)
    (H : MvPolynomial (Fin n) R) (hH : (MvPolynomial.map (IsLocalRing.residue R) H).IsHomogeneous d)
    (code : Code (Fin n) R (R ⧸ Ideal.span ({π^b} : Set R)) B 0)
    (works : ∀v : Fin n→ℕ, (∑i,v i)≤d →
      let x (i : Fin n) := π^b*node q hq π digit (v i)
      ∃t, run (finiteProjection π p) (lowerProjection π b p hbp) x code =
        some (t,finiteProjection π p (eval x H))) :
    ∃t, run (finiteProjection π p) (lowerProjection π b p hbp) (fun _ => 0) code =
        some (t,finiteProjection π p (eval (fun _ => 0) H)) ∧
      ∃ C : Output (Fin n) (IsLocalRing.ResidueField R), C.length≤4*t.length+3 ∧
        homogeneousComponent d (C.body.formal.values X C.port)=MvPolynomial.map (IsLocalRing.residue R) H := by
  classical
  let φ := finiteProjection π p
  let ψ := lowerProjection π b p hbp
  let x (v : Fin n→ℕ) (i : Fin n) := π^b*node q hq π digit (v i)
  obtain ⟨t,ht⟩ := works (fun _ => 0) (by simp)
  have ht0 : run φ ψ (fun _ => 0) code=some (t,φ (eval (fun _ => 0) H)) := by
    simpa [node] using ht
  have hh : ψ (φ (π^b))=0 := by
    change Ideal.Quotient.mk (Ideal.span ({π^b} : Set R)) (π^b)=0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  have hcommon (v : Fin n→ℕ) (hv : (∑i,v i)≤d) :
      UnitCircuit.run φ t (x v)=some (φ (eval (x v) H)) := by
    obtain ⟨s,hs⟩ := works v hv
    apply (run_common φ ψ (x := fun _ => 0) (x' := x v) _ code t s _ _ ht0 hs).2
    funext i
    simp only [Function.comp_apply,x,map_zero,map_mul,hh,zero_mul]
  have node0 : node q hq π digit 0=0 := by simp [node]
  let tr (_ : Unit) := t
  let select (_ _ : Fin n→ℕ) := ()
  have active (z : Unit) : ∃u v : Fin n→ℕ,(∀i,u i<q^0) ∧ (∑i,v i)≤Fintype.card Unit*d/q^0 ∧ select u v=z :=
    ⟨fun _ => 0,fun _ => 0,by simp,by simp,Subsingleton.elim _ _⟩
  obtain ⟨z,_,_,_,_,_,C,hcost,hcorrect⟩ := unit_trace_component hq π hπ0 hπ hgen digit h0 hsep b d 0 p hb
    (by simpa using hp) tr H hH select active (by
      intro u v hu hv
      have hu0 : u=fun _ => 0 := by funext i; have hi := hu i; simpa using hi
      subst u
      simpa only [tr,select,node0,pow_zero,one_mul,zero_add,x,φ] using hcommon v (by simpa using hv))
  exact ⟨t,ht0,C,hcost,hcorrect⟩

#print axioms low_control_component

end Paper7.LowControl

import Paper7.AlgebraNativeFrozenWords
import Paper7.AlgebraNativeFinitePrograms

/-! The actual frozen node is a typed coordinate program. All inverse
and reciprocal coefficients are public; private operations are sums,
products, downward projections and the single final exact shift. -/

namespace Paper7.NativePrograms

open TruncatedProbeMenu NativeFinite NativeProbes NativeRow Polynomial Finset
open scoped Polynomial BigOperators

variable {A J X I : Type} [CommRing A] [Algebra Base A] [Fintype J]
  (b : Module.Basis J Base A) (raw : I→X→ℤ)

theorem retained {caps w n q} (z : Fin n→NativeWords.Word A w)
    (data : Fin n→X→NativeWords.Word A w) (h : ∀j,Coordinates b raw caps w (data j)) (i : Fin q) :
    Coordinates b raw caps w (fun x=>retain z (fun j=>data j x) q i) := by
  simp only [retain,interpolate,finset_sum_coeff,coeff_C_mul]
  apply sum
  intro j _
  exact mul b raw (h j) (constant b raw caps w ((NativeProbes.basis z j).coeff i.val))

theorem jet {a u M caps w} (κ : Base→+*NativeWords.Word A w) (t : NativeMesh.Points a u)
    (data : Fin (NativeMesh.count (NativeMesh.height M u) t)→X→NativeWords.Word A w)
    (h : ∀j,Coordinates b raw caps w (data j))
    (i : Fin (NativeMesh.count (NativeMesh.height M u) t)) :
    Coordinates b raw caps w (fun x=>(jets κ t (fun j=>data j x)).coeff i.val) := by
  simp only [jets_expand,finset_sum_coeff,coeff_smul,smul_eq_mul]
  apply sum
  intro j _
  exact mul b raw (h j)
    (constant b raw caps w (((NativeChart.piece t (NativeMesh.height M u) j.val).map κ).coeff i.val))

end Paper7.NativePrograms

namespace Paper7.NativeShadow.Frozen

open NativeNetwork NativePackets NativeFinite NativeProbes NativeRow NativePrograms Polynomial Finset
open scoped Polynomial BigOperators
attribute [local instance] Classical.propDecidable

variable {S A R J X I : Type} [CommRing S] [CommRing A] [CommRing R] [Algebra ℚ R]
  [Algebra TruncatedProbeMenu.Base A] [Fintype J] {N : Net A}
  (D : Order S A R) (G : Frozen S N) (b : Module.Basis J TruncatedProbeMenu.Base A)
  (raw : I→X→ℤ) {p w : ℕ} {caps : List ℕ}
  (kids : X→(t : G.Point)→G.Probe→G.Choice p t→Fin 64→NativeWords.Word A (G.work p w t))
  (given : ∀t j β g,Coordinates b raw caps (G.work p w t) (fun x=>kids x t j β g))

include given in
theorem local_program (t : G.Point)
    (i : Fin (NativeMesh.count (NativeMesh.height (wires G.F.P) G.u) t)) :
    Coordinates b raw caps (G.work p w t) (fun x=>G.localWords D p w (kids x) t i) := by
  apply NativePrograms.retained
  intro j
  apply NativePrograms.sum
  intro β _
  apply NativePrograms.prod
  intro g _
  exact given t j β g

include given in
theorem jets_program (i : Index G.a G.u (wires G.F.P)) :
    Coordinates b raw caps (G.work p w i.1) (fun x=>G.jetWords D p w (kids x) i) := by
  apply jet
  intro j
  exact G.local_program D b raw kids given i.1 j

include given in
theorem numerator_program :
    Coordinates b raw caps (G.poleBudget+w) (fun x=>
      numerator (D.coeff.comp D.base) w (fun i=>G.work p w i.1)
        (fun i=>G.work_row p w i.1) (G.jetWords D p w (kids x))) := by
  apply NativePrograms.sum
  intro i _
  apply NativePrograms.mul
  · exact constant b raw caps (G.poleBudget+w) _
  · exact NativePrograms.project b raw (G.work_row p w i.1) (G.jets_program D b raw kids given i)

include given in
theorem return_program {c : ℕ} (cap : G.poleBudget ≤ c)
    (legal : ∀x,Legal b w G.poleBudget
      (numerator (D.coeff.comp D.base) w (fun i=>G.work p w i.1)
        (fun i=>G.work_row p w i.1) (G.jetWords D p w (kids x)))) :
    Coordinates b raw (c::caps) w (fun x=>G.finiteOutput D b p w (kids x)) :=
  NativePrograms.quotient b raw cap (G.numerator_program D b raw kids given) legal

#print axioms local_program
#print axioms jets_program
#print axioms return_program

end Paper7.NativeShadow.Frozen

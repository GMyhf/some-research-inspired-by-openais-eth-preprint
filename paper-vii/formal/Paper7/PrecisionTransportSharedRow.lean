import Paper7.AlgebraNativeFrozenWords
import Paper7.FinitePrecisionEffective

/-! Reducing an entire working row commutes with its final shift.
A common lift below is used only to prove the two finite executions
agree. Neither execution accepts such a lift as input. -/
noncomputable section
namespace Paper7.NativeFinite
variable {A J:Type} [CommRing A] [Algebra TruncatedProbeMenu.Base A] [Fintype J]
theorem down_divide (b:Module.Basis J TruncatedProbeMenu.Base A) {v w:ℕ} (vw:v≤w) (a:ℕ)
    (x:NativeWords.Word A (a+w)):
    down vw (divide b w a x)=divide b v a (down (Nat.add_le_add_left vw a) x):=by
  apply coord_injective b v;funext j
  rw [down_coord,divide,coord_pack,divide,coord_pack,down_coord]
  exact EffectivePrecision.narrow_shift vw a _
end Paper7.NativeFinite

namespace Paper7.NativeShadow.Frozen
open NativeNetwork NativeFinite NativeRow
open scoped Classical BigOperators
variable {S A R J:Type} [CommRing S] [CommRing A] [CommRing R] [Algebra ℚ R]
  [Algebra TruncatedProbeMenu.Base A] [Fintype J] {N:Net A} (D:Order S A R) (G:Frozen S N)
omit [CommRing A] [Algebra TruncatedProbeMenu.Base A] in
theorem work_mono (p:ℕ) {v w:ℕ} (vw:v≤w) (t:G.Point):G.work p v t≤G.work p w t:=
  max_le_max_left _ (Nat.add_le_add_left vw _)
omit [Algebra TruncatedProbeMenu.Base A] in
theorem accumulator_lifts (p w:ℕ) (x:(t:G.Point)→G.Probe→G.Choice p t→Fin 64→A):
    numerator (D.coeff.comp D.base) w (fun i=>G.work p w i.1) (fun i=>G.work_row p w i.1)
        (G.jetWords D p w (fun t j β g=>NativeWords.reduce A (G.work p w t) (x t j β g)))=
      NativeWords.reduce A (budget G.a G.u (NativePackets.wires G.F.P)+w) (∑i,(D.coeff.comp D.base) (scaled i)*G.jetLifts D p x i):=by
  rw [funext (G.jetWords_reduce D p w x),numerator_reduce]
theorem common_return (b:Module.Basis J TruncatedProbeMenu.Base A) (p:ℕ) {v w:ℕ} (vw:v≤w)
    (hi:(t:G.Point)→G.Probe→G.Choice p t→Fin 64→NativeWords.Word A (G.work p w t))
    (lo:(t:G.Point)→G.Probe→G.Choice p t→Fin 64→NativeWords.Word A (G.work p v t))
    (each:∀t j β g,down (G.work_mono p vw t) (hi t j β g)=lo t j β g):
    down vw (G.finiteOutput D b p w hi)=G.finiteOutput D b p v lo:=by
  let x (t:G.Point) (j:G.Probe) (β:G.Choice p t) (g:Fin 64):=NativeWords.sectionOf (G.work p w t) (hi t j β g)
  have high_:(fun t j β g=>NativeWords.reduce A (G.work p w t) (x t j β g))=hi:=by
    funext t j β g;exact NativeWords.section_spec _ _
  have low_:(fun t j β g=>NativeWords.reduce A (G.work p v t) (x t j β g))=lo:=by
    funext t j β g
    rw [←each,←NativeWords.section_spec (G.work p w t) (hi t j β g),down_reduce]
  rw [←high_,←low_]
  unfold finiteOutput output
  rw [G.accumulator_lifts D,G.accumulator_lifts D,down_divide,down_reduce]
end Paper7.NativeShadow.Frozen
#print axioms Paper7.NativeFinite.down_divide
#print axioms Paper7.NativeShadow.Frozen.common_return

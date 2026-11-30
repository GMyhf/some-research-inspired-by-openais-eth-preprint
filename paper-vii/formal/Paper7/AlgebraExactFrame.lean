import Paper7.AlgebraNativeSizes
import Paper7.AlgebraTaperedMesh
import Paper7.AlgebraTaperedOrigin

/-! A single genuine source call, including the prescribed tapered nodes,
precision-independent exact real-tile interpolation, all feasible mode
vectors, real child nets, every probe, and final origin recovery. -/

namespace Paper7.NativeNetwork

open Polynomial Finset NativeTiles NativePackets NativePacketSum NativeCauchy NativeDeformation
open scoped Polynomial BigOperators
attribute [local instance] Classical.propDecidable

variable {R K : Type} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K] {N : Net R}

structure Frame (K : Type) [Field K] {R : Type} (N : Net R) where
  a : ℕ
  B : ℕ
  u : ℕ
  ha : 0<a
  hu : 0<u
  hu_le : u≤a
  F : Packing N a B
  positive : 0<wires F.P
  views : (t:NativeMesh.Points a u)→Ownership F (NativePole.level (origin a) t.val) 64
  padding : (t:NativeMesh.Points a u)→Padding F (views t)
  probes : (t:NativeMesh.Points a u)→Fin (wires F.P*(2^(a+1)-1)+1)→K
  distinct : ∀t,Function.Injective (probes t)

namespace Frame

variable (S : Frame K N)

abbrev Node := NativeMesh.Points S.a S.u
abbrev Probe := Fin (wires S.F.P*(2^(S.a+1)-1)+1)
abbrev ModesAt (t : S.Node) := Pick (NativeTiles.Modes (S.views t).tiles) (wires S.F.P)
abbrev Tuple (t : S.Node) := {β:S.ModesAt t // totalDegreeOf β≤wires S.F.P}

def atParameter (t : S.Node) (j : S.Probe) : K :=
  Rat.castHom K (NativeMesh.value t)+Rat.castHom K (NativeMesh.period S.a)*S.probes t j

noncomputable def matrixAt (t : S.Node) (j : S.Probe) : MatrixEntry S.F.P K :=
  fun _ i k => (original (origin S.a) (address S.F.P i k)).eval₂ (Rat.castHom K) (S.atParameter t j)

noncomputable def childAt (φ : K→+*R) (t : S.Node) (j : S.Probe) (β : S.Tuple t) (g : Fin 64) : Net R :=
  childNet S.F (S.views t) φ (S.matrixAt t j) β.val g

omit [Algebra ℚ R] in
theorem smaller (φ : K→+*R) (t : S.Node) (j : S.Probe) (β : S.Tuple t) (g : Fin 64) :
    Fintype.card (S.childAt φ t j β g).E<Fintype.card N.E := by
  have hn := S.positive; rw [wire_count] at hn
  have small := child_shrinks S.F (S.views t) (S.padding t) hn g
  change Fintype.card (ChildEdge S.F (S.views t) g)<_
  omega

noncomputable def fullPoly : R[X] := deformPoly S.F.P (leftValue S.F) (rightValue S.F)

private theorem scalars (φ : K→+*R) : φ.comp (Rat.castHom K)=algebraMap ℚ R := Subsingleton.elim _ _

private theorem point_matrix (φ : K→+*R) (t : S.Node) (j : S.Probe) (p i k) :
    φ (S.matrixAt t j p i k) =
      (original (origin S.a) (address S.F.P i k)).eval₂ (algebraMap ℚ R) (φ (S.atParameter t j)) := by
  rw [matrixAt,Polynomial.hom_eval₂,scalars]

theorem probe_step (φ : K→+*R) (t : S.Node) (j : S.Probe) :
    (NativeHermite.chart (NativeMesh.value t) (NativeMesh.period S.a) S.fullPoly).eval (φ (S.probes t j))=
      ∑β:S.Tuple t,∏g,contraction (S.childAt φ t j β g) := by
  classical
  have qcast (z:ℚ) : φ (Rat.castHom K z)=(algebraMap ℚ R) z := DFunLike.congr_fun (scalars φ) z
  have atP : φ (S.atParameter t j)=(algebraMap ℚ R) (NativeMesh.value t)+
      (algebraMap ℚ R) (NativeMesh.period S.a)*φ (S.probes t j) := by simp only [atParameter,map_add,map_mul,qcast]
  rw [NativeHermite.chart,eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X,←atP,fullPoly,at_point]
  simp_rw [←point_matrix S φ t j]
  have al : leftValue S.F=fun y=>∏g,retainedRow S.F (S.views t) g (splitRows (S.views t).tiles y g) :=
    funext (split_old_row S.F (S.views t))
  have ar : rightValue S.F=fun y=>∏g,retainedCol S.F (S.views t) g (splitCols (S.views t).tiles y g) :=
    funext (split_old_col S.F (S.views t))
  rw [al,ar,group_step,←sum_filter]
  rw [sum_subtype (p:=fun β:S.ModesAt t => totalDegreeOf β≤wires S.F.P) _ (by simp)]
  apply sum_congr rfl; intro β _
  apply prod_congr rfl; intro g _
  exact (child_contraction S.F (S.views t) φ (S.matrixAt t j) β.val g).symm

noncomputable def combine (φ : K→+*R) (child : (t:S.Node)→S.Probe→S.Tuple t→Fin 64→R) : R :=
  NativeHermite.recover NativeMesh.value NativeMesh.distinct (NativeMesh.count (NativeMesh.height (wires S.F.P) S.u))
    (NativeMesh.period S.a) (fun t =>
      NativeProbes.retain (fun j=>φ (S.probes t j)) (fun j=>∑β:S.Tuple t,∏g,child t j β g) _)

theorem combine_correct (φ : K→+*R) :
    S.combine φ (fun t j β g=>contraction (S.childAt φ t j β g))=contraction N := by
  classical
  let P := S.fullPoly
  let n := NativeMesh.count (a:=S.a) (u:=S.u) (NativeMesh.height (wires S.F.P) S.u)
  have dp : P.natDegree≤wires S.F.P*(2^(S.a+1)-1) := degree _ _ _
  have sumDeg := NativeMesh.budget S.ha S.hu S.positive (NativeMesh.height_budget (M:=wires S.F.P) S.hu)
  have deg : P.degree<↑(∑t:S.Node,n t) := P.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (dp.trans_lt sumDeg))
  have data (t:S.Node) : NativeProbes.retain (fun j=>φ (S.probes t j)) (fun j=>∑β:S.Tuple t,∏g,contraction (S.childAt φ t j β g)) (n t)=
      fun i:Fin (n t)=>(NativeHermite.chart (NativeMesh.value t) (NativeMesh.period S.a) P).coeff i.val := by
    have sep : NativeProbes.Separated (fun j=>φ (S.probes t j)) := by
      intro i j hij; rw [←map_sub]; exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun e=>hij (S.distinct t e)))).map φ
    simp_rw [←probe_step]
    apply NativeProbes.retain_correct _ sep
    apply Nat.lt_succ_of_le
    apply (natDegree_comp_le ..).trans
    have affine (x y : R) : (C x+C y*X).natDegree≤1 :=
      (natDegree_add_le ..).trans (max_le (by rw [natDegree_C]; omega)
        ((natDegree_C_mul_le ..).trans natDegree_X_le))
    exact (Nat.mul_le_mul dp (affine _ _)).trans (by rw [Nat.mul_one])
  unfold combine
  have rep := funext data
  rw [rep]
  rw [NativeHermite.recovery _ _ _ _ (NativeMesh.period_ne S.a) P deg]
  exact (at_origin S.F.P S.F.M _ _).trans (packing_value S.F)

#print axioms smaller
#print axioms probe_step
#print axioms combine_correct

end Frame
end Paper7.NativeNetwork

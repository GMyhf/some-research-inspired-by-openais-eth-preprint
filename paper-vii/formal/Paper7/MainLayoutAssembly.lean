import Paper7.MainLayoutGeometry
import Paper7.MainLayoutTail
import Paper7.MainReconstruction

/-! Assembly of the supplied-incidence packing into the exact data consumed by
the marked scanner. Every copy contributes all its bad character rows at every
group, including rows that become zero after a column restriction. -/

namespace Paper7.MainLayout.Packing
open scoped BigOperators Polynomial
open Polynomial MainGroups MainMeasurements MainScan

variable {T V F : Type} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V]
variable {I:F→Type} {target:(Σ f,I f)→V} {r h:ℕ}
variable (P:Packing T (Fin r) V (Σ f,I f) F (Fin h) target Sigma.fst)

abbrev BadRows (T : Type) [Fintype T] [DecidableEq T] (r lo k:ℕ) :=
  (measurementRows (T := T) (A := Fin r) lo k : Finset _)

abbrev RowAddress (T : Type) [Fintype T] [DecidableEq T] (h r lo k:ℕ) :=
  Fin h × (BadRows T r lo k : Type)

noncomputable def tableEntry (lo k:ℕ) (t:T) (g:Fin r)
    (j:Fin (Fintype.card (RowAddress T h r lo k))) (a:Fin (P.size t g)) : ℤ :=
  let adr := (Fintype.equivFin (RowAddress T h r lo k)).symm j
  pushRow (P.cells adr.1) (character adr.2.val) (P.coordinates t ⟨g,a⟩)

theorem table_norm (lo k:ℕ) (t:T) (g:Fin r) (j:Fin (Fintype.card (RowAddress T h r lo k))) :
    ∑ a, |P.tableEntry lo k t g j a|≤(Fintype.card (Label T (Fin r)):ℤ) := by
  let adr := (Fintype.equivFin (RowAddress T h r lo k)).symm j
  exact push_norm (P.cells adr.1) (character adr.2.val) (entry_abs adr.2.val)
    (fun a => P.coordinates t ⟨g,a⟩) (fun _ _ eq => eq_of_heq (Sigma.mk.inj_iff.mp ((P.coordinates t).injective eq)).2)

noncomputable def enum (X : Type) [Fintype X] : Enumeration X :=
  ⟨Finset.univ.toList,Finset.nodup_toList _,fun _ => Finset.mem_toList.mpr (Finset.mem_univ _)⟩

noncomputable def layout (lo k:ℕ) (t:T) : Layout V F where
  ng := r
  size := P.size t
  coords := P.coordinates t
  owner := fun f => P.facLabel f t
  count := fun _ => Fintype.card (RowAddress T h r lo k)
  C := P.tableEntry lo k t
  D := Fintype.card (Label T (Fin r))
  norm := P.table_norm lo k t
  order := fun _ => enum _

theorem dimension (lo k:ℕ) (t:T) :
    (∑g,(P.layout lo k t).count g) = r*(h*binomialTail (Fintype.card T) r lo k) := by
  simp [layout,RowAddress,BadRows,Fintype.card_prod,Fintype.card_coe,measurement_count]

theorem layout_norm (lo k:ℕ) (t:T) :
    (P.layout lo k t).D=(r*r)^Fintype.card T := by simp [layout,Label,Fintype.card_prod]

theorem valid (lo k:ℕ) (nodes:T→ℚ) (nonzero:∀t,nodes t≠0) (t:T) :
    ValidKernel (P.layout lo k t) (P.physicalRow (alternator lo k) nodes) (nodes t) := by
  intro i g foreign ξ vanishes
  let loc (a:Fin (P.size t g)) := P.coordinates t ⟨g,a⟩
  let cell := P.cells (P.place i).1
  let x := fillBlock cell loc ξ
  have measured (b:Label T (Fin r)) (hb:b∈measurementRows lo k) : ∑ y,(character b y:ℤ)*x y=0 := by
    let code : RowAddress T h r lo k := ⟨(P.place i).1,⟨b,hb⟩⟩
    have hh := vanishes ((Fintype.equivFin _ ) code)
    change (∑ a, (P.tableEntry lo k t g ((Fintype.equivFin _) code) a:ℚ)*ξ a)=0 at hh
    simp only [tableEntry,Equiv.symm_apply_apply,code,push_cast] at hh
    rw [← push_pair cell (fun y => ((character b y:ℤ):ℚ)) loc ξ]
    exact hh
  have supp (v:Label T (Fin r)) (hv:(v t).1≠g) : x v=0 := by
    apply Finset.sum_eq_zero
    intro a _
    apply if_neg
    intro e
    exact hv ((P.coherent (P.place i).1 v (loc a) e t).trans (P.coordinates_label t g a))
  change (∑ a,(P.physicalRow (alternator lo k) nodes i (loc a)).eval (nodes t)*ξ a)=0
  rw [physical_pair]
  apply row_foreign (alternator lo k) nodes nonzero (P.place i).2 t g _ x supp (measurement_kernel lo k x measured)
  rwa [P.owns]

theorem reconstruct [Fintype F] {R:Type} [CommRing R] [Algebra ℚ R] (lo k q:ℕ)
    (nodes:T→ℚ) (distinct:Function.Injective nodes) (nonzero:∀t,nodes t≠0)
    (φ:(f:F)→MvPolynomial (I f) R) (w:V→Bool→R)
    (capacity:(whole φ).totalDegree*k<Fintype.card T*(q+1)) :
    (∑ a,mark w a*MvPolynomial.eval (fun i => MainDifferences.point a (target i)) (whole φ))=
      ∑ t,∑ j:Fin (q+1),algebraMap ℚ R (MainHermite.weight nodes distinct (q+1) t j)*
        MainReconstruction.readJet (q+1) j (MainReconstruction.node (P.layout lo k t) q
          (P.physicalRow (alternator lo k) nodes) (nodes t) φ w) :=
  MainReconstruction.exact nodes distinct (P.layout lo k) q k _ target (P.physical_restore _ _)
    (fun i v => (P.physical_degree _ _ i v).trans (alternator_degree lo k)) (P.valid lo k nodes nonzero) φ w capacity

end Paper7.MainLayout.Packing

#print axioms Paper7.MainLayout.Packing.dimension
#print axioms Paper7.MainLayout.Packing.valid
#print axioms Paper7.MainLayout.Packing.reconstruct

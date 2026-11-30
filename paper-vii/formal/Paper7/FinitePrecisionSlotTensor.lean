import Paper7.FinitePrecisionContrast
import Paper7.FinitePrecisionDenseTests

/-! The full multilinear block coefficient of the graph contraction times
an arbitrary lifted denominator equals the graph form times its constant. -/

namespace Paper7.ProductContraction

open MvPolynomial
open scoped BigOperators

variable {E L U A R S : Type} [Fintype E] [DecidableEq E] [Fintype L] [Fintype U] [Fintype A] [CommRing R] [CommRing S]

def blockOf (l : E→L) (u : E→U) : RawPair l u A→L⊕U :=
  Sum.elim (fun z=>Sum.inl z.1) (fun z=>Sum.inr z.1)

noncomputable def graphForm (R : Type) [CommRing R] (l : E→L) (u : E→U) :
    MvPolynomial (RawPair l u A) R := partition l u (fun v z=>X (.inl ⟨v,z⟩)) (fun v z=>X (.inr ⟨v,z⟩))

theorem graphForm_map (l : E→L) (u : E→U) (φ : R→+*S) :
    MvPolynomial.map φ (graphForm R l u : MvPolynomial (RawPair l u A) R)=graphForm S l u := by
  unfold graphForm
  rw [map_partition]
  apply congrArg₂ (partition l u) <;> funext v z <;> simp [mapTables]

theorem graphForm_eval (l : E→L) (u : E→U) (T : Tables l A R) (W : Tables u A R) :
    eval (rawValue l u T W) (graphForm R l u)=partition l u T W := by
  unfold graphForm
  rw [map_partition]
  apply congrArg₂ (partition l u) <;> funext v z <;> simp [mapTables,rawValue]

theorem partition_vertex_scale (l : E→L) (u : E→U) (c : L→R) (d : U→R)
    (T : Tables l A R) (W : Tables u A R) :
    partition l u (fun v z=>c v*T v z) (fun v z=>d v*W v z)=
      (∏ v,c v)*(∏ v,d v)*partition l u T W := by
  simp only [partition,sideValue,Finset.prod_mul_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem graphForm_blockMap (l : E→L) (u : E→U) (T : Tables l A R) (W : Tables u A R) :
    blockMap (blockOf l u) (rawValue l u T W) (graphForm R l u)=
      monomial (allBlocks (L⊕U)) (partition l u T W) := by
  let B := blockMap (blockOf l u) (rawValue l u T W)
  let C' := (C : R→+* MvPolynomial (L⊕U) R)
  have he : B (graphForm R l u)=
      partition l u (fun v z=>(X (.inl v))*C' (T v z)) (fun v z=>(X (.inr v))*C' (W v z)) := by
    unfold graphForm
    rw [map_partition]
    apply congrArg₂ (partition l u) <;> funext v z <;> simp [B,blockMap,rawValue,blockOf,mapTables,C',mul_comm]
  rw [show blockMap (blockOf l u) (rawValue l u T W)=B from rfl,he,partition_vertex_scale]
  change _*partition l u (mapTables l C' T) (mapTables u C' W)=_
  rw [←map_partition,monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
  simp [Fintype.prod_sum_type,C',mul_comm]

variable {G J : Type}

theorem blockMap_const (block : G→J) (dir : G→R) (P : MvPolynomial G R) :
    coeff 0 (blockMap block dir P)=eval (0 : G→R) P := by
  have he : (eval (0 : J→R)).comp (blockMap block dir)=eval (0 : G→R) := by
    apply MvPolynomial.ringHom_ext <;> intro t <;> simp [blockMap]
  rw [←constantCoeff_eq,←eval_zero]
  exact DFunLike.congr_fun he P

theorem slot_graph_times (l : E→L) (u : E→U) (T : Tables l A R) (W : Tables u A R)
    (V : MvPolynomial (RawPair l u A) R) :
    slotValue (blockOf l u) (rawValue l u T W) (graphForm R l u*V)=
      partition l u T W*eval (0 : RawPair l u A→R) V := by
  unfold slotValue
  rw [map_mul,graphForm_blockMap]
  simpa only [add_zero,blockMap_const] using
    coeff_monomial_mul 0 (allBlocks (L⊕U)) (partition l u T W)
      (blockMap (blockOf l u) (rawValue l u T W) V)

/-- A merely numerical cross-multiplied identity on the binary dense
alternatives determines the entire direction contraction. -/
theorem graph_contrast (l : E→L) (u : E→U) (b p : ℕ) (hb : 0<b)
    (hp : b*(Fintype.card L+Fintype.card U)+1≤p)
    (T0 T1 : Tables l A ℤ) (W0 W1 : Tables u A ℤ) (P V : MvPolynomial (RawPair l u A) ℤ)
    (tests : ∀ z : (L⊕U)→Bool,
      let dir := fun i=>(2:ℤ)^b*(if z (blockOf l u i) then rawValue l u T1 W1 i else rawValue l u T0 W0 i)
      (2:ℤ)^p∣eval dir P-eval dir (graphForm ℤ l u*V)) :
    let φ := Int.castRingHom (ZMod 2)
    let T (v:L) (x : Ports l v→A) := φ (T1 v x-T0 v x)
    let W (v:U) (x : Ports u v→A) := φ (W1 v x-W0 v x)
    slotValue (blockOf l u) (rawValue l u T W) (MvPolynomial.map φ P)=
      partition l u T W*eval 0 (MvPolynomial.map φ V) := by
  let φ := Int.castRingHom (ZMod 2)
  have he := binary_contrast (blockOf l u) (rawValue l u T0 W0) (rawValue l u T1 W1) b p hb
    (by simpa using hp) P (graphForm ℤ l u*V) tests
  have hd : (fun i=>φ (rawValue l u T1 W1 i-rawValue l u T0 W0 i))=
      rawValue l u (fun v z=>φ (T1 v z-T0 v z)) (fun v z=>φ (W1 v z-W0 v z)) := by
    funext i;cases i <;> rfl
  dsimp only at he ⊢
  change slotValue _ (fun i=>φ _) _=slotValue _ (fun i=>φ _) _ at he
  rw [hd,map_mul,graphForm_map,slot_graph_times] at he
  exact he

#print axioms graphForm_blockMap
#print axioms slot_graph_times
#print axioms graph_contrast

end Paper7.ProductContraction

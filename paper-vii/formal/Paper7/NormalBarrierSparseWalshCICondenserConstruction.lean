import Paper7.NormalBarrierSparseWalshCICondenserField
import Paper7.NormalBarrierSparseWalshCICondenserNeighbors
import Paper7.NormalBarrierSparseWalshCICondenserParameters

/-! Unconditional binary linear sensing families with their exact
parameter choices and normalized loss, including the empty input
width. The two field moduli and the noncube are determined publicly. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Condenser
open QuadraticVerifier BinaryModulus QuotientRecovery Finset Polynomial Parameters
open scoped BigOperators Classical Polynomial

theorem relabel_seeds {I D D' B : Type*} [Fintype D] [Fintype D'] (e : D'≃D) (h : D→I→B) (S : Finset I) :
    (visited (fun t i=>h (e t) i) S).card=(visited h S).card := by
  let iso:=e.prodCongr (Equiv.refl B)
  suffices eq : (visited (fun t i=>h (e t) i) S).map iso.toEmbedding=visited h S by rw [←eq,card_map]
  ext p;rw [mem_map]
  constructor
  · rintro ⟨_,ha,rfl⟩
    obtain ⟨⟨x,t⟩,hx,rfl⟩:=mem_image.mp ha
    exact mem_image.mpr ⟨(x,e t),mem_product.mpr ⟨(mem_product.mp hx).1,mem_univ _⟩,rfl⟩
  · intro hit
    obtain ⟨⟨x,t⟩,hx,rfl⟩:=mem_image.mp hit
    refine ⟨(e.symm t,h t x),?_,?_⟩
    · apply mem_image.mpr
      exact ⟨(x,e.symm t),mem_product.mpr ⟨(mem_product.mp hx).1,mem_univ _⟩,by simp⟩
    · simp [iso]

theorem choose_family (t c w s : ℕ) (tp : 0<t) (sp : 0<s) (sc : s≤2^w) :
    ∃H:Fin (q t c w)→(X w→ₗ[F]X (m t c w s*d t c w)),∃loss_:ℕ,
      c*loss_≤q t c w ∧ ∀S:Finset (X w),S.card≤4*s →
        (q t c w-loss_)*S.card≤(visited (fun z x=>H z x) S).card := by
  obtain ⟨δ,wd⟩:=Nat.exists_eq_succ_of_ne_zero (even_degree t c w).2.ne'
  let first:=selected (δ+1)
  let K:=AdjoinRoot (divisor first)
  letI : Fact (Irreducible (divisor first)):=⟨selected_irreducible _ (by omega)⟩
  letI : Fintype K := Fintype.ofEquiv (X (δ+1)) (chart first).toEquiv
  have kd : Fintype.card K=2^(δ+1) := (Fintype.card_congr (chart first).toEquiv).symm.trans (card_cube _)
  have kz : Fintype.card K=q t c w := by rw [kd,q,wd]
  have even : Even (δ+1) := (congrArg Even wd).mp (even_degree t c w).1
  obtain ⟨v,hv⟩:=even
  have third : 3∣2^(δ+1)-1 := by rw [hv,←two_mul];exact even_third _
  obtain ⟨e,large,short⟩:=degree_choice w
  let g : K[X]:=Polynomial.X^(3^e)-C (decode first (selectedWord first))
  have gm : g.Monic:=monic_X_pow_sub_C _ (by positivity : (3:ℕ)^e≠0)
  have gd : g.natDegree=3^e:=natDegree_X_pow_sub_C
  letI : Fact (Irreducible g):=⟨public_modulus first third e⟩
  letI : CharP (AdjoinRoot g) 2 := charP_of_injective_algebraMap (algebraMap F _).injective 2
  let basis : K≃ₗ[F]QuadraticVerifier.X (d t c w):=by rw [wd];exact (chart first).symm
  let H:=seed gm basis w (b t c w) (m t c w s)
  let order : Fin (q t c w)≃K := (finCongr (kz.symm.trans kd)).trans ((numbered _).trans (chart first).toEquiv)
  let cost:=m t c w s*((u t c w-1)*(g.natDegree-1))
  refine ⟨fun a=>H (order a),cost,loss t c w s _ sp sc (by simpa only [gd] using short),?_⟩
  intro S cap
  have room := cap.trans ((entropy sp sc).1.trans (capacity tp c w s))
  have result_ := binary_expansion gm (by rw [gd];positivity) (by simpa only [gd] using large) basis (b t c w) (m t c w s) S room
  rw [relabel_seeds order (fun a x=>H a x)]
  rw [kz] at result_
  exact result_

end Paper7.NormalBarrier.SparseWalshCI.Condenser
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.choose_family

import Paper7.NormalBarrierSparseWalshCIMatrix

/-! Build the public seed matrices, including the field moduli, from
integers. The decoder receives no promised hash family as input. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Condenser
open QuadraticVerifier BinaryModulus QuotientRecovery BinaryBasis Polynomial Finset Parameters
open scoped BigOperators Polynomial

def outer (w : ℕ) := Nat.log 3 (w+1)+1

theorem outer_bounds (w : ℕ) : w≤3^outer w ∧ 3^outer w≤3*(w+1) := by
  have h:=Nat.lt_pow_succ_log_self (b:=3) (by decide) (w+1)
  have l:=Nat.pow_log_le_self 3 (by omega : w+1≠0)
  exact ⟨by unfold outer;omega,by unfold outer;rw [pow_succ'];exact Nat.mul_le_mul_left _ l⟩

def seedMatrices (w n b m : ℕ) : (d : ℕ)→Vector (Blocks w m d) (2^d)
  | 0=>Vector.replicate _ (Vector.replicate _ (Vector.replicate _ (Vector.replicate 0 0,0)))
  | d+1=>
    let g:=selected (d+1)
    let a:=selectedWord g
    Vector.ofFn (fun t=>blocks g a (word (d+1) t) n b w m)

def maps {w m d : ℕ} (lib : Vector (Blocks w m d) (2^d)) (t : Fin (2^d)) := matrix (lib[t.val]'t.isLt)

theorem seed_matrices_expand (δ b w m : ℕ) (even : Even (δ+1)) (S : Finset (X w)) (small : S.card≤(2^b)^m) :
    (2^(δ+1)-m*((2^b-1)*(3^outer w-1)))*S.card≤
      (visited (fun t i=>maps (seedMatrices w (3^outer w) b m (δ+1)) t i) S).card := by
  let g:=selected (δ+1)
  let a:=selectedWord g
  let K:=AdjoinRoot (divisor g)
  letI : Fact (Irreducible (divisor g)):=⟨selected_irreducible _ (by omega)⟩
  letI : Fintype K:=Fintype.ofEquiv (X (δ+1)) (chart g).toEquiv
  let n:=3^outer w
  let f:=binomial n (decode g a)
  have fp : 0<n:=by dsimp [n];positivity
  have gm : f.Monic:=monic_X_pow_sub_C _ fp.ne'
  have deg : f.natDegree=n:=natDegree_X_pow_sub_C
  obtain ⟨l,hl⟩:=even
  have third : 3∣2^(δ+1)-1:=by rw [hl,←two_mul];exact even_third _
  letI : Fact (Irreducible f):=⟨public_modulus g third (outer w)⟩
  letI : CharP (AdjoinRoot f) 2:=charP_of_injective_algebraMap (algebraMap F _).injective 2
  let G:=seed gm (chart g).symm w b m
  have e:=binary_expansion gm (by rw [deg];exact fp) (by rw [deg];exact (outer_bounds w).1) (chart g).symm b m S small
  let seedOrder:Fin (2^(δ+1))≃K:=(numbered _).trans (chart g).toEquiv
  have equivalent (t : Fin (2^(δ+1))) : maps (seedMatrices w n b m (δ+1)) t=G (seedOrder t) := by
    simp only [maps,seedMatrices,Vector.getElem_ofFn]
    have v:=actual_seed g a (word (δ+1) t) n fp b w m
    change matrix (blocks g a (word (δ+1) t) n b w m)=G ((chart g) ((numbered _) t))
    exact v.trans (congrArg G (chart_packed g ((numbered _) t)).symm)
  change _≤(visited (fun t i=>maps (seedMatrices w n b m (δ+1)) t i) S).card
  simp only [equivalent]
  rw [relabel_seeds seedOrder (fun t i=>G t i) S]
  have kc:Fintype.card K=2^(δ+1):=(Fintype.card_congr (chart g).toEquiv).symm.trans (card_cube _)
  rw [kc,deg] at e;exact e

def parameterMatrices (t c w s : ℕ) :=
  seedMatrices w (3^outer w) (b t c w) (m t c w s) (d t c w)

theorem public_expansion (t c w s : ℕ) (tp : 0<t) (sp : 0<s) (sc : s≤2^w) :
    ∃loss_:ℕ,c*loss_≤q t c w ∧ ∀S:Finset (X w),S.card≤4*s →
    (q t c w-loss_)*S.card≤(visited (fun a x=>maps (parameterMatrices t c w s) a x) S).card := by
  refine ⟨m t c w s*((u t c w-1)*(3^outer w-1)),loss t c w s _ sp sc (outer_bounds w).2,?_⟩
  intro S cap
  have room:=cap.trans ((entropy sp sc).1.trans (capacity tp c w s))
  unfold parameterMatrices q
  obtain ⟨δ,wd⟩:=Nat.exists_eq_succ_of_ne_zero (even_degree t c w).2.ne'
  rw [wd]
  exact seed_matrices_expand δ _ _ _ ((congrArg Even wd).mp (even_degree t c w).1) S room

end Paper7.NormalBarrier.SparseWalshCI.Condenser
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.public_expansion

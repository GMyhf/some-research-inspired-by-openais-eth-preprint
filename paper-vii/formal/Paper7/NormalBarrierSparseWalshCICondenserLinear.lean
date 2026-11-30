import Paper7.NormalBarrierSparseWalshCICondenserExpansion

/-! The binary restriction of the GUV construction. A fixed seed
first embeds the message as low polynomial coefficients, applies
Frobenius powers in the residue field, and emits all coordinates. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Condenser
open QuadraticVerifier Polynomial Finset
open scoped Polynomial BigOperators Classical
variable {K : Type*} [Field K] [Algebra F K] {g : K[X]}

def message (g : K[X]) (w : ℕ) : X w→ₗ[F]AdjoinRoot g where
  toFun x:=AdjoinRoot.mk g (series (fun i=>algebraMap F K (x i)))
  map_add' x y:=by
    unfold series;simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' a x:=by
    rcases field_zero_or_one a with rfl | rfl <;> simp [series]

theorem message_injective (gm : g.Monic) (gp : 0<g.natDegree) (cap : w≤g.natDegree) :
    Function.Injective (message g w) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hz
  let p:=series (fun i=>algebraMap F K (x i))
  have short : p.natDegree<g.natDegree := (series_deg _).trans_lt (by omega)
  have cleared : p=0 := by
    by_contra nz
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt gm nz short hz
  have all_:=(series_zero _).mp cleared
  funext i
  exact (algebraMap F K).injective (by simpa using congrFun all_ i)

def columns (gm : g.Monic) [CharP (AdjoinRoot g) 2] (b m : ℕ) (a : K) :
    AdjoinRoot g→ₗ[F](Fin m→K) where
  toFun z:=output gm (2^b) m z a
  map_add' z t:=by
    funext i
    simp only [output,coord,←pow_mul,add_pow_char_pow,map_add,eval_add,Pi.add_apply]
  map_smul' s z:=by
    rcases field_zero_or_one s with rfl | rfl
    · funext i;simp [output,coord]
    · simp

def flatten (basis : K≃ₗ[F]X d) (m : ℕ) : (Fin m→K)≃ₗ[F]X (m*d) where
  toFun ys i:=let p:=finProdFinEquiv.symm i;basis (ys p.1) p.2
  invFun v i:=basis.symm (fun j=>v (finProdFinEquiv (i,j)))
  left_inv ys:=by
    funext i
    apply basis.injective
    simp only [LinearEquiv.apply_symm_apply,Equiv.symm_apply_apply]
  right_inv v:=by
    funext i
    simp only [LinearEquiv.apply_symm_apply,Prod.mk.eta,Equiv.apply_symm_apply]
  map_add' x y:=by funext i;simp
  map_smul' s x:=by funext i;simp

def seed (gm : g.Monic) [CharP (AdjoinRoot g) 2] (basis : K≃ₗ[F]X d)
    (w b m : ℕ) (a : K) : X w→ₗ[F]X (m*d) :=
  (flatten basis m).toLinearMap.comp ((columns gm b m a).comp (message g w))

theorem seed_apply (gm : g.Monic) [CharP (AdjoinRoot g) 2] (basis : K≃ₗ[F]X d)
    (w b m : ℕ) (a : K) (x : X w) :
    seed gm basis w b m a x=flatten basis m (output gm (2^b) m (message g w x) a) := rfl

end Paper7.NormalBarrier.SparseWalshCI.Condenser
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.columns
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.message_injective

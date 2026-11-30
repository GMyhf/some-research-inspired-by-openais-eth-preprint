import Paper7.MainExactParityFactors
import Paper7.MainReconstruction

/-! The actual sparse tests in independent incidence variables are processed
by the original representative scans and Hermite readout at the recomputed
jet order, over any rational coefficient algebra including formal markers. -/
namespace Paper7.MainExactParity
open MainGroups MainReconstruction
open scoped BigOperators Polynomial Classical
variable {V F R:Type} {I:F→Type} [Fintype V] [DecidableEq V] [Fintype F] [CommRing R] [Algebra ℚ R]

def budget (terms:∀f,List (Finset (I f))) (k:F→ℕ):ℕ:=∑f,k f*(terms f).length
def qex (d b Q:ℕ):ℕ:=b*d/Q
noncomputable def localFactor (terms:∀f,List (Finset (I f))) (f:F):MvPolynomial (I f) R:=
  MvPolynomial.map (algebraMap ℚ R) (original (terms f))
omit [Fintype F] in
theorem changed (terms:∀f,List (Finset (I f))) (f:F):
    (localFactor (R:=R) terms f).totalDegree≤(original (terms f)).totalDegree:=
  Finset.sup_mono (MvPolynomial.support_map_subset ..)

theorem budget_le (terms:∀f,List (Finset (I f))) (k:F→ℕ) (width length:ℕ)
    (hw:∀f,k f≤width) (hl:∀f,(terms f).length≤length):
    budget terms k≤Fintype.card F*(width*length):=by
  calc
    _≤∑ _f:F,width*length:=Finset.sum_le_sum (fun f _=>Nat.mul_le_mul (hw f) (hl f))
    _=_:=by simp

theorem whole_degree (terms:∀f,List (Finset (I f))) (k:F→ℕ)
    (width:∀f t,t∈terms f→t.card≤k f):
    (whole (localFactor (R:=R) terms)).totalDegree≤budget terms k:=by
  apply (MvPolynomial.totalDegree_finset_prod ..).trans
  exact Finset.sum_le_sum (fun f _=>(MvPolynomial.totalDegree_rename_le ..).trans
    ((changed terms f).trans (original_degree _ _ (width f))))

theorem capacity (terms:∀f,List (Finset (I f))) (k:F→ℕ)
    (width:∀f t,t∈terms f→t.card≤k f) (b Q:ℕ) (hQ:0<Q):
    (whole (localFactor (R:=R) terms)).totalDegree*b<Q*(qex (budget terms k) b Q+1):=by
  have small:=Nat.mul_le_mul_right b (whole_degree (R:=R) terms k width)
  exact small.trans_lt (by simpa [qex,Nat.mul_comm] using Nat.lt_mul_div_succ (b*budget terms k) hQ)

variable [∀f,Fintype (I f)] [∀f,DecidableEq (I f)]
noncomputable def localBits (coord:(Σf,I f)→V) (A:Finset V) (f:F):Finset (I f):=
  Finset.univ.filter (fun i=>coord ⟨f,i⟩∈A)
def consistent (terms:∀f,List (Finset (I f))) (coord:(Σf,I f)→V) (A:Finset V):Prop:=
  ∀f,Even (MainParity.monomialCount (terms f) (localBits coord A f))

omit [Fintype V] in
theorem value (terms:∀f,List (Finset (I f))) (coord:(Σf,I f)→V) (A:Finset V):
    MvPolynomial.eval (fun i=>MainDifferences.point (R:=R) A (coord i)) (whole (localFactor terms))=
    if consistent terms coord A then 1 else 0:=by
  classical
  have ev (f:F):MvPolynomial.eval (fun i=>MainDifferences.point (R:=R) A (coord ⟨f,i⟩))
      (localFactor terms f)=if Even (MainParity.monomialCount (terms f) (localBits coord A f)) then 1 else 0:=by
    let bit:=MainDifferences.point (R:=ℚ) (localBits coord A f)
    have eq:(fun i=>MainDifferences.point (R:=R) A (coord ⟨f,i⟩))=algebraMap ℚ R∘bit:=by
      funext i;by_cases h:coord ⟨f,i⟩∈A <;> simp [localBits,bit,MainDifferences.point,h]
    rw [localFactor,MvPolynomial.eval_map,eq,←MvPolynomial.eval₂_comp,show bit=MainDifferences.point _ from rfl,
      original_boolean]
    split <;> simp
  simp only [whole,map_prod,MvPolynomial.eval_rename,Function.comp_def,ev,Finset.prod_boole]
  simp [consistent]

theorem scheduled (terms:∀f,List (Finset (I f))) (k:F→ℕ) (width:∀f t,t∈terms f→t.card≤k f)
    (b Q:ℕ) (hQ:0<Q) (p:Fin Q→ℚ) (inj:Function.Injective p) (L:Fin Q→Layout V F)
    (row:(Σ f,I f)→V→ℚ[X]) (coord:(Σf,I f)→V)
    (restore:∀i v,(row i v).eval 0=if v=coord i then 1 else 0)
    (bound:∀i v,(row i v).natDegree≤b) (kernel:∀t,ValidKernel (L t) row (p t)) (weights:V→Bool→R):
    let q:=qex (budget terms k) b Q
    (∑A:Finset V,if consistent terms coord A then mark weights A else 0)=
    ∑t,∑j:Fin (q+1),algebraMap ℚ R (MainHermite.weight p inj (q+1) t j)*
      readJet (q+1) j (node (L t) q row (p t) (localFactor terms) weights):=by
  let q:=qex (budget terms k) b Q
  have orig:=MainReconstruction.exact p inj L q b row coord restore bound kernel (localFactor terms) weights
    (by simpa only [Fintype.card_fin] using capacity (R:=R) terms k width b Q hQ)
  apply Eq.trans _ orig
  apply Finset.sum_congr rfl
  intro A _
  rw [value];split <;> simp

end Paper7.MainExactParity
#print axioms Paper7.MainExactParity.scheduled

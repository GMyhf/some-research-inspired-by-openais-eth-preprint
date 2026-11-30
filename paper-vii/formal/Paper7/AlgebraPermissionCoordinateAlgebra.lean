import Paper7.AlgebraPermissionCoordinateMachine
import Paper7.AlgebraNativeWordCoordinates
import Paper7.AlgebraJetEntrances

/-! Interpret the actual machine arrays in the original finite free
two-power quotient. Its selected jet output is the corresponding low
coefficient of the product of arbitrary polynomial representatives. -/
namespace Paper7.PermissionCoordinateAlgebra
open FinitePrecision NativeFinite Polynomial PermissionCoordinateMachine
open scoped BigOperators Polynomial
variable {A:Type} [CommRing A] [Algebra TruncatedProbeMenu.Base A] {e:ℕ}
  (B:Module.Basis (Fin e) TruncatedProbeMenu.Base A)

noncomputable def coordinate (w:ℕ) (k:Fin e):NativeWords.Word A w→+Word w where
  toFun x:=coord B w x k
  map_zero':=by rw [←map_zero (NativeWords.reduce A w),coord_reduce];simp
  map_add' x y:=coord_add B w x y k

def at_ {S:Type} [Zero S] (f:Fin e→S) (i:ℕ):S:=if h:i<e then f ⟨i,h⟩ else 0
theorem index {S:Type} [Zero S] (f:Fin e→S) (i:Fin e):at_ f i=f i:=by simp [at_]
noncomputable def inputAt (w:ℕ) (X:(NativeWords.Word A w)[X]) (r i:ℕ):Word w:=at_ (coord B w (X.coeff r)) i
noncomputable def constants (w:ℕ) (i j k:ℕ):Word w:=
  at_ (fun a:Fin e=>at_ (fun b:Fin e=>at_ (fun t:Fin e=>TruncatedProbeMenu.reduce w (B.repr (B a*B b) t)) k) j) i

theorem one {w:ℕ} (x y:NativeWords.Word A w) (k:Fin e):
    ∑i∈Finset.range e,∑j∈Finset.range e,(at_ (coord B w x) i*at_ (coord B w y) j)*constants B w i j k=
      coord B w (x*y) k:=by
  rw [NativeFinite.coord_mul]
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl;intro i _
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl;intro j _
  simp only [constants,index]

theorem product {w:ℕ} (X Y:(NativeWords.Word A w)[X]) (q:ℕ) (k:Fin e):
    value e q k (inputAt B w X) (inputAt B w Y) (constants B w)=coord B w ((X*Y).coeff q) k:=by
  unfold value
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>X.coeff i*Y.coeff j)]
  change _=coordinate B w k _
  rw [map_sum]
  apply Finset.sum_congr rfl;intro r _;exact one B _ _ k

theorem representative {w ell:ℕ} (X Y X' Y':(NativeWords.Word A w)[X])
    (hX:∀i:Fin ell,X.coeff i=X'.coeff i) (hY:∀j:Fin ell,Y.coeff j=Y'.coeff j) (q:Fin ell) (k:Fin e):
    value e q k (inputAt B w X) (inputAt B w Y) (constants B w)=coord B w ((X'*Y').coeff q) k:=by
  rw [product,JetEntrances.well_defined hX hY q]

#print axioms one
#print axioms product
#print axioms representative
end Paper7.PermissionCoordinateAlgebra

import Paper7.AlgebraPermissionCompanionCanonical
import Paper7.AlgebraPermissionJetLinearCells

/-! Live physical word arrays representing arbitrary elements of the
actual iterated quotient. Each issued arithmetic operation acts on
that quotient and preserves the complete earlier memory prefix. -/
namespace Paper7.PermissionJetRingRegisters
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision NativeFinite MainReconstruction
  PermissionCoordinateJet PermissionCoordinateAlgebra PermissionCompanionCanonical PermissionCompanionPolynomial
  PermissionJetProductCell PermissionJetLinearCells Polynomial
open scoped Polynomial
variable (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)

abbrev AlgebraWord (f:TruncatedProbeMenu.Base[X]) (w ell:ℕ):=Jet (NativeWords.Word (AdjoinRoot f) w) ell
noncomputable def array {w ell:ℕ} (x:AlgebraWord f w ell):ℕ→ℕ→Word w:=entry (basis f hm degree) x
noncomputable def table (w:ℕ):ℕ→ℕ→ℕ→Word w:=PermissionCompanionSource.matrix (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
def rep {w ell:ℕ} (m:ℤ→Bool) (a:ℕ) (x:AlgebraWord f w ell):Prop:=holds m ell (n+1) a (array f hm degree x)
theorem component {w ell:ℕ} (x:AlgebraWord f w ell) (r:Fin ell) (k:Fin (n+1)):
    array f hm degree x r k=coord (basis f hm degree) w (readJet ell r x) k:=by simp only [array,entry,index]

theorem multiply {w ell:ℕ} (m:ℤ→Bool) (a b t d:ℕ) (x y:AlgebraWord f w ell)
    (fit:fits w ell (n+1) a b t d) (ax:rep f hm degree m a x) (by_:rep f hm degree m b y)
    (tc:tableHolds m (n+1) t (table (n:=n) f w)):
    let out:=rows 0 m (PermissionJetProductFile.full w ell (n+1) a b t d)
    (∀j:ℕ,j<d → out j=m j) ∧ rep f hm degree out d (x*y):=by
  obtain ⟨saved,val⟩:=PermissionJetProductFile.semantic w ell (n+1) a b t d (by omega) m _ _ _ fit ax by_ tc
  refine ⟨saved,?_⟩;intro r k hr hk
  let rr:Fin ell:=⟨r,hr⟩;let kk:Fin (n+1):=⟨k,hk⟩
  exact (val r k hr hk).trans (congrArg (encode w) ((PermissionCompanionPhysical.value_ (basis f hm degree) (AdjoinRoot.root f)
    (coeffs f) (powers f hm degree) (relation f hm degree) x y rr kk).trans (component f hm degree _ rr kk).symm))

def act {S:Type} [CommRing S] (add:Bool) (x y:S):S:=if add then x+y else x-y
theorem linear_value {w ell:ℕ} (add:Bool) (x y:AlgebraWord f w ell) (r:Fin ell) (k:Fin (n+1)):
    readOp add (array f hm degree x r k) (array f hm degree y r k)=array f hm degree (act add x y) r k:=by
  simp only [component];cases add
  · simp only [readOp,act,Bool.false_eq_true,if_false,readJet,map_sub,coeff_sub,coord_sub]
  · simp only [readOp,act,if_true,readJet,map_add,coeff_add,coord_add]

theorem linear {w ell:ℕ} (add:Bool) (m:ℤ→Bool) (a b d:ℕ) (x y:AlgebraWord f w ell)
    (aFit:reg w a (ell*(n+1))≤d) (bFit:reg w b (ell*(n+1))≤d) (ax:rep f hm degree m a x) (by_:rep f hm degree m b y):
    let out:=rows 0 m (PermissionJetLinearCells.full add w (ell*(n+1)) a b d)
    (∀j:ℕ,j<d → out j=m j) ∧ rep f hm degree out d (act add x y):=by
  obtain ⟨saved,val⟩:=derived add w ell _ a b d (by omega) m _ _ aFit bFit ax by_
  refine ⟨saved,?_⟩;intro r k hr hk
  exact (val r k hr hk).trans (congrArg (encode w) (linear_value f hm degree add x y ⟨r,hr⟩ ⟨k,hk⟩))

theorem unchanged {w ell:ℕ} {m b:ℤ→Bool} {a d:ℕ} (x:AlgebraWord f w ell) (old:∀j:ℕ,j<d → b j=m j)
    (room:a+w*(ell*(n+1))≤d) (given:rep f hm degree m a x):rep f hm degree b a x:=
  keep _ m b old room given

#print axioms multiply
#print axioms linear
end Paper7.PermissionJetRingRegisters

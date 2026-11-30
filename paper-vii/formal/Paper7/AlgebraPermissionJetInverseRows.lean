import Paper7.AlgebraPermissionJetInverseSource
import Paper7.AlgebraPermissionJetInverseLoop
import Paper7.AlgebraPermissionJetInverseLength

/-! One uninterrupted physical row file: read the monic source,
construct its multiplication table, initialize 1, run residue
powering, and apply Newton on the same preserved input and table. -/
namespace Paper7.PermissionJetInverseRows
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionJetRingRegisters
  PermissionJetInverseSource PermissionJetProductCell PermissionJetSeedRound PermissionJetInverseLoop
  PermissionCoordinateUnit PermissionCompanionPolynomial Polynomial
open scoped Polynomial
def middle (w ell n:ℕ):=pos false w ell (n+1) (unitBase w ell (n+1)) n
def result (w ell n:ℕ):=pos true w ell (n+1) (middle w ell n) (w+ell)
def code_ (w ell n:ℕ):List Row:=
  let e:=n+1;let t:=tableBase w ell e;let d:=unitBase w ell e
  prepare w ell n++(PermissionJetInverseLoop.file false w ell e 0 t d n++
    PermissionJetInverseLoop.file true w ell e 0 t (middle w ell n) (w+ell))
variable (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
theorem output {w ell:ℕ} (x:AlgebraWord f w ell):
    let e:=n+1;let xs:=PermissionJetInverseSource.file ell (array f hm degree x) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
    let out:=rows 0 (memory xs) (code_ w ell n)
    xs.length=w*(ell*e+e) ∧ rep f hm degree out (result w ell n) (lift x (w+ell) (PermissionCoordinateUnit.seed x n)):=by
  let e:=n+1;let t:=tableBase w ell e;let d:=unitBase w ell e
  let m:=memory (PermissionJetInverseSource.file ell (array f hm degree x) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f))
  let m0:=rows 0 m (prepare w ell n);let z:=middle w ell n
  have dt:t≤d:=by unfold d unitBase zeroBase t;omega
  have axend:0+size w ell e≤d:=by rw [Nat.zero_add];exact dt
  have tend:t+w*(e*e*e)≤d:=Nat.le_add_right _ _
  have dz:d≤z:=Nat.le_add_right _ _
  obtain ⟨len,ax,one,table⟩:=prepared f hm degree x
  have first:=run_ f hm degree false m0 0 t d n x 1 axend tend ax one table
  let m1:=rows 0 m0 (PermissionJetInverseLoop.file false w ell e 0 t d n)
  have ax':rep f hm degree m1 0 x:=unchanged f hm degree x first.1 axend ax
  have t':=table_keep _ m0 m1 first.1 tend table
  have s:rep f hm degree m1 z (PermissionCoordinateUnit.seed x n):=by rw [←PermissionJetInverseLoop.seed];exact first.2
  have second:=run_ f hm degree true m1 0 t z (w+ell) x (PermissionCoordinateUnit.seed x n) (axend.trans dz) (tend.trans dz) ax' s t'
  dsimp only;simp only [code_,rows_append]
  exact ⟨len,PermissionJetInverseLoop.lifted x _ _ ▸ second.2⟩

theorem unit [Fact (Irreducible (f.map PermissionCoordinateUnramified.red))]
    {w ell:ℕ} (hw:0<w) (hl:0<ell) (x:AlgebraWord f w ell) (regular:IsUnit x):
    let xs:=PermissionJetInverseSource.file ell (array f hm degree x) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
    let out:=rows 0 (memory xs) (code_ w ell n)
    x*inverse x n w ell=1 ∧ rep f hm degree out (result w ell n) (inverse x n w ell):=by
  have correct:=PermissionCoordinateUnramified.actual f hm n w ell degree hw hl x regular
  exact ⟨correct,PermissionJetInverseLength.padded x n w ell correct ▸ (output f hm degree x).2⟩
#print axioms output
#print axioms unit
end Paper7.PermissionJetInverseRows

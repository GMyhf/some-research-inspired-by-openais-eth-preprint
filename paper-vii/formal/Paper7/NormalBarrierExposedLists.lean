import Paper7.NormalBarrierExposedGeometry
import Paper7.NormalBarrierPhysicalContext
import Paper7.NormalBarrierPinnedDegree

/-! Actual nonzero lists on the reflected source child. All supplied
interior cut states range over the literal working-ring entries.
The chart and every private pin are explicit and input-independent. -/

noncomputable section
namespace Paper7.NormalBarrier.ExposedSupport
open DNNF Crossing Records OwnerCut PinnedHost ExposureSeats SourceSeats
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000

variable {I:Type} [Fintype I] [LinearOrder I] {G:Graph I} {k r b:ℕ} (A:Chart G k r b)
  (R:Type) [CommRing R] (n:ℕ) (cut:Node A R n→Bool)

abbrev realTables := portTable (chartGeometry A R n) (chartValue A R n)
abbrev lifts (ψ:R→+*ZMod 2) :=
  portTable (chartGeometry A R n) (fun v z x=>bitLift ψ (chartValue A R n v z x))

def lowLists (t:ℝ) (z:I→Bool) :=
  let N:=chartGeometry A R n
  let F:=realTables A R n
  let xy:=parts (originals N cut) z
  (active (fun j x=>west N cut (fun _=>Bool) F j x≠0) xy.1:ℝ)≤t ∧
    (active (fun j y=>east N cut (fun _=>Bool) F j y≠0) xy.2:ℝ)≤t


variable (ψ:R→+*ZMod 2) (φ:TruncatedProbeMenu.Base→+*R)

def srcContext : Context G := naturalContext (chartGeometry A R n) cut (fun _=>Bool) (lifts A R n ψ) (chart_lift A R n ψ φ)

theorem src_low (t:ℝ) (z:I→Bool) (within:lowLists A R n cut t z) : (srcContext A R n cut ψ φ).low t z :=
  actual_low (chartGeometry A R n) cut _ (lifts A R n ψ) (chart_lift A R n ψ φ) ψ (realTables A R n)
    (fun _ _ _=>(lift_residue ψ _).symm) z t within.1 within.2

include ψ φ in
theorem source_matched (M:Matching G (originals (chartGeometry A R n) cut)) :
    let N:=chartGeometry A R n
    let F:=realTables A R n
    (4/3:ℝ)^M.edges.card≤
      (∑x,mu (1/3) x*(active (fun j x=>leftRecord N cut (fun _=>Bool) M F j x≠0) x:ℝ))*
      (∑y,mu (1/3) y*(active (fun j y=>rightRecord N cut (fun _=>Bool) M F j y≠0) y:ℝ)) :=
  ring_lists (chartGeometry A R n) cut _ M ψ (realTables A R n) (lifts A R n ψ)
    (fun _ _ _=>(lift_residue ψ _).symm) (chart_lift A R n ψ φ)

theorem available (G:Graph I) (Δ:ℕ) (hd:∀i,(G.adj i).card≤Δ) [Inhabited (Fin r)] (g h:Fin r)
    (density:(Fintype.card (Wire G×Bool):ℚ)/Fintype.card (MainLayout.Label (Fin k) (Fin r))≤(b*4*2^(k+2):ℕ)/8)
    (variance:(2:ℚ)*Fintype.card (Wire G×Bool)*max 2 (Δ+1)≤(((b*4*2^(k+2):ℕ):ℚ)/8)^2) :
    Nonempty (Chart G k r b) := by
  classical
  obtain ⟨l,c,slots,core,good,classes⟩ := public_allocation (own G) g h (max 2 (Δ+1))
    (degree_bound G Δ hd) (le_max_left ..) density variance
  exact ⟨⟨l,c,slots,good,classes,fun _=>true,g,core⟩⟩

theorem physical_menu {J:Type} [Fintype J] {K A₀ B D:J→ℕ} (C:∀j,Chart G (K j) (A₀ j) (B j))
    (W:J→Type) [∀j,CommRing (W j)] (cuts:∀j,Node (C j) (W j) (D j)→Bool)
    (reduce:∀j,W j→+*ZMod 2) (coeff:∀j,TruncatedProbeMenu.Base→+*W j) (t:J→ℝ)
    {m:ℕ} {c:ℝ} (ν:(I→Bool)→ℝ) (positive:∀z,0≤ν z) (law:MenuBound G ν m c)
    (balance:∀j,Balanced m (originals (chartGeometry (C j) (W j) (D j)) (cuts j))) (bound:∀j,0≤t j) :
    mass ν (fun z=>∃j,lowLists (C j) (W j) (D j) (cuts j) (t j) z)≤(∑j,t j)*Real.exp (-c) := by
  let F (j:J):=srcContext (C j) (W j) (D j) (cuts j) (reduce j) (coeff j)
  apply (mass_mono positive (Q:=fun z=>∃j,(F j).low (t j) z) _).trans (law F t balance bound)
  rintro z ⟨j,h⟩
  exact ⟨j,src_low (C j) (W j) (D j) (cuts j) (reduce j) (coeff j) (t j) z h⟩

end Paper7.NormalBarrier.ExposedSupport

#print axioms Paper7.NormalBarrier.ExposedSupport.source_matched
#print axioms Paper7.NormalBarrier.ExposedSupport.physical_menu

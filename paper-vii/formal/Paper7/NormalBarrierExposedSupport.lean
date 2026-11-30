import Paper7.NormalBarrierRoutedSupport

/-! The physical complete assignments surviving the low-bit test are
in bijection with the old hard assignments satisfying all original
local factors. Every column pair and each auxiliary pin is eliminated
by an explicitly invertible change of variables. -/

noncomputable section
namespace Paper7.NormalBarrier.ExposedSupport
open FinitePrecision NativeNetwork NativeTiles NativePackets NativeCauchy ModeLabels SelectedRows SelectedPacket
  NativePacketSum MenuRows ZeroMode SubdivisionSpin ExposedOrdinary Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {R:Type} [CommRing R]

theorem allEqual {W:Type} [Fintype W] (x y:W→Bool) :
    (∏w,if x w=y w then (1:R) else 0)=if x=y then 1 else 0 := by
  classical
  by_cases h:x=y
  · simp [h]
  · rw [if_neg h]
    obtain ⟨w,no⟩ : ∃w,x w≠y w := not_forall.mp (fun same=>h (funext same))
    exact prod_eq_zero (mem_univ w) (if_neg no)

variable {a B d r n:ℕ} {N:Net R} (F:Packing N a B) (O:Ownership F d r) (D:Binary N)
    (t:Word (a+1)) (ψ:R→+*ZMod 2)

def rowCondition (g:Fin r) (x:Owned F O g→Bool) :=
  ψ (retainedRow F O g (route O.tiles t g (assign F O D (fun u=>x u.1))))≠0

def pairedColumns (g:Fin r) : {x:ColBits O.tiles g // colCondition t ψ F O g x} ≃
    {x:Owned F O g→Bool // rowCondition F O D t ψ g x} := by
  let W := Owned F O g
  let view := (pairAssignment W).trans (assignEquiv F O D g)
  let P (pair:(W→Bool)×(W→Bool)) := colCondition t ψ F O g (view pair)
  let e : {x:ColBits O.tiles g // colCondition t ψ F O g x} ≃ {b // P b} :=
    Equiv.subtypeEquiv view.symm (fun x=>by simp [P])
  apply e.trans (graphFiber id P _ _)
  intro x y
  have cols : retainedCol F O g (view (x,y))=if x=y then 1 else 0 := by
    change retainedCol F O g (assign F O D ((pairAssignment W) (x,y)))=_
    rw [column_product]
    simpa only [pairAssignment,Equiv.coe_fn_mk,Bool.false_eq_true,ite_false,ite_true] using (allEqual (R:=R) x y)
  have diag : view (y,y)=assign F O D (fun u=>y u.1) := by
    change assign F O D ((pairAssignment W) (y,y))=assign F O D (fun u=>y u.1)
    apply congrArg (assign F O D (g:=g))
    funext a; simp [pairAssignment]
  simp only [P,colCondition,cols,id_eq]
  by_cases h:x=y
  · subst x; simp [diag,rowCondition]
  · simp [h]

variable {E V U:Type} [Fintype E] [Fintype V] [Fintype U]
  (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R) (pol:U→Bool)
  (F₀:Packing (network own T pol) a B) (O₀:Ownership F₀ d r)
  (s:Symbols B r) (small:d<a) (lab:Printed O₀.tiles s) (ac:Active d t)
  (P₀:Plan own T pol F₀ O₀ t)

def pinnedSpins (g:Fin r) :
    {x:Owned F₀ O₀ g→Bool // rowCondition F₀ O₀ (binary own T pol) t ψ g x} ≃
      {h:Hard own T pol F₀ O₀ t P₀ g→Bool // ψ (hardFactor own T pol F₀ O₀ t P₀ g h)≠0} := by
  let code := coding own T pol F₀ O₀ s small t lab ac P₀ g
  let view := (Equiv.prodComm _ _).trans code
  let P (b:(Pin own T pol F₀ O₀ g→Bool)×(Hard own T pol F₀ O₀ t P₀ g→Bool)) :=
    rowCondition F₀ O₀ (binary own T pol) t ψ g (view b)
  let e : {x:Owned F₀ O₀ g→Bool // rowCondition F₀ O₀ (binary own T pol) t ψ g x} ≃ {b // P b} :=
    Equiv.subtypeEquiv view.symm (fun x=>by simp [P])
  apply e.trans (graphFiber (fun _ u=>pol u.val) P _ _)
  intro k h
  change ψ (retainedRow F₀ O₀ g (route O₀.tiles t g (assign F₀ O₀ (binary own T pol)
    (fun u=>code (h,k) u.1))))≠0 ↔ _
  rw [retained own T pol F₀ O₀ s small t lab ac P₀ h k,allEqual]
  by_cases eq:k=fun u=>pol u.val <;> simp [eq]

def oldFactors (x:E→Bool) := ∏v:V,T v (fun q=>x q.val.1)

def originalHard :
    {h:Hard own T pol F₀ O₀ t P₀ P₀.core→Bool // ψ (hardFactor own T pol F₀ O₀ t P₀ P₀.core h)≠0} ≃
      {x:E→Bool // ψ (oldFactors own T x)≠0} := by
  let lift := (coreEdge own T pol F₀ O₀ t P₀).arrowCongr (Equiv.refl Bool)
  refine Equiv.subtypeEquiv lift.symm (fun h=>?_ )
  have row : hardFactor own T pol F₀ O₀ t P₀ P₀.core h=oldFactors own T (lift.symm h) := by
    rw [hardFactor,←(coreRow own T pol F₀ O₀ t P₀).prod_comp]
    rfl
  rw [row]

def exposedAssignments (z:R) (φ:TruncatedProbeMenu.Base→+*R) :
    surviving ψ (child (n:=n) s small t z F₀ O₀ P₀.core) ≃ {x:E→Bool // ψ (oldFactors own T x)≠0} :=
  (routed s small t z φ ψ F₀ O₀ lab P₀.core).trans
    ((pairedColumns F₀ O₀ (binary own T pol) t ψ P₀.core).trans
      ((pinnedSpins t ψ own T pol F₀ O₀ s small lab ac P₀ P₀.core).trans (originalHard t ψ own T pol F₀ O₀ P₀)))

end Paper7.NormalBarrier.ExposedSupport

#print axioms Paper7.NormalBarrier.ExposedSupport.exposedAssignments

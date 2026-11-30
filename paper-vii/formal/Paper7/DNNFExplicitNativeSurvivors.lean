import Paper7.DNNFExplicitNativeMenus
import Paper7.NormalBarrierExposedCount

/-! Preserve the per-assignment support under the actual common-host
renumbering and identify every surviving full physical assignment
with an original signed CNF model. -/
noncomputable section
namespace Paper7.DNNF.Explicit.NativeLayout
open NativeNetwork NativePackets NativeTiles NativeCauchy ModeLabels SelectedRows SourceSeats ExposureSeats MeshRatio
open NormalBarrier.ExposedSupport
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 8192
variable {R:Type} [CommRing R]

def renamed {A B:Net R} {a b d r n:ℕ} (e:NativeRename.Iso A B) (F:Packing A a b)
    (O:Ownership F d r) (s:Symbols b r) (sm:d<a) (t:FinitePrecision.Word (a+1)) (z:R)
    (φ:TruncatedProbeMenu.Base→+*R) (ψ:R→+*ZMod 2) (lab:Printed O.tiles s) (g:Fin r):
    surviving ψ (NormalBarrier.ExposedSupport.child (n:=n) s sm t z (NativeRename.transport e F) (NativeRename.owners e F O) g)≃
      surviving ψ (NormalBarrier.ExposedSupport.child (n:=n) s sm t z F O g):=by
  let q:=routed (n:=n) s sm t z φ ψ (NativeRename.transport e F) (NativeRename.owners e F O) lab g
  let p:=routed (n:=n) s sm t z φ ψ F O lab g
  refine q.trans ((Equiv.subtypeEquivRight (fun x:ColBits O.tiles g=>?_)).trans p.symm)
  unfold colCondition
  rw [NativeRename.row_factor,NativeRename.col_factor];rfl

variable (N:ℕ) [NeZero N] (z:Variable N→Bool) (ψ:R→+*ZMod 2)
theorem old_alive (y:Wire N→Bool):
    ψ (NormalBarrier.ExposedSupport.oldFactors (owner N) (tensors N R z) y)≠0 ↔
      y=assignment N z ∧ (graph N).pos (z ∘ PinnedFile.name N):=by
  rw [←all_rows]
  simp [NormalBarrier.ExposedSupport.oldFactors,tensors,map_prod,Finset.prod_ne_zero_iff,apply_ite]

def originalModels:{y:Wire N→Bool // ψ (NormalBarrier.ExposedSupport.oldFactors (owner N) (tensors N R z) y)≠0} ≃
    {x:Variable N→Bool // DefinitionalCNF.Holds (PinnedFile.ordinary N z) x} where
  toFun p:=⟨z,(PinnedFile.satisfies N z z).mpr ⟨rfl,((old_alive N z ψ _).mp p.property).2⟩⟩
  invFun x:=⟨assignment N z,(old_alive N z ψ _).mpr ⟨rfl,((PinnedFile.satisfies N z x.val).mp x.property).2⟩⟩
  left_inv p:=Subtype.ext (((old_alive N z ψ _).mp p.property).1.symm)
  right_inv x:=Subtype.ext (((PinnedFile.satisfies N z x.val).mp x.property).1.symm)

def survivingModels (n:ℕ) (φ:TruncatedProbeMenu.Base→+*R):
    surviving ψ (NormalBarrier.ExposedSupport.child (n:=n) (symbols 0) (show 0<short N+2 by omega) (origin (short N+2)+1) 0
       (reflecting N R z) (reflectedGroups N R z 0) 0) ≃
       {x:Variable N→Bool // DefinitionalCNF.Holds (PinnedFile.ordinary N z) x}:=by
  let l:=rowWords N;let c:=colWords N;let t:=tensors N R z;let o:=owner N
  let pol:=oldSigns o l c (fit N) (place N) (core N)
  let F:=backPack o (place N) (core N) t pol
  let O:=backGroups o l c (place N) (core N) (placed N) t pol 0
  let e:=identical o l c t (fit N) (place N) (core N)
  let plan:=backPlan o l c (place N) (core N) (placed N) t pol 0 (rows_zero N)
  have ac:Active 0 (origin (short N+2)+1):=⟨0,by rw [plus_node (by omega)];norm_num⟩
  let q:=renamed (n:=n) e F O (symbols 0) (show 0<short N+2 by omega) (origin (short N+2)+1) 0 φ ψ
    (printed 0) 0
  let p:=exposedAssignments (n:=n) (origin (short N+2)+1) ψ o t pol F O (symbols 0) (by omega)
    (printed 0) ac plan 0 φ
  exact q.trans (p.trans (originalModels N z ψ))

end Paper7.DNNF.Explicit.NativeLayout
#print axioms Paper7.DNNF.Explicit.NativeLayout.survivingModels

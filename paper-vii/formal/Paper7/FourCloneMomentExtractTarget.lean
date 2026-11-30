import Paper7.FourCloneMomentGroupDerivative
import Paper7.FourCloneMomentChangeNetwork
import Paper7.FourCloneMomentRealMass
import Paper7.FourCloneMomentTargetExistence

/-! Identify the original whole first coefficient as the product
of the acquired integer source moment, the untouched group masses
and a positive sum over the eligible physical target rows. -/
noncomputable section
namespace Paper7.FourCloneMoment.ProbeDerivative
open NativeNetwork NativePackets NativeTiles SelectedRows NativeCauchy SelectedPacket ModeLabels
  FinitePrecision NativePacketSum TrivSqZeroExt MarkedRows
open scoped Classical DualNumber BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
  (σ:V→Bool) {a B r n:ℕ} (F:Packing (CNF.network G reg ℚ σ) a B) (O:Ownership F 0 r)
  (s:Symbols B r) (live:0<a) (pr:Printed O.tiles s) (sep:Routing.separate F)
abbrev A:=CNF.inRing G reg σ F D
abbrev C:=CNF.inChart G reg σ F O D
theorem oldRoundtrip (g:Fin r) (x:Bits O.tiles g):
    old_ (A G reg σ F) (C G reg σ F O) g x=inherited O.tiles (retainedRow F O) (retainedCol F O) g x:=
  CNF.old_map G reg σ (A G reg σ F) (C G reg σ F O) forget g x
include live pr sep in
theorem base0 (g:Fin r):mass (A G reg σ F) (C G reg σ F O) s g=(CNF.baseNat G reg σ F O g:ℚ):=by
  rw [←CNF.base_acquired (n:=0) G reg σ F O s live rationalMap live pr sep g,SelectedRecurrence.child_value,value,mass]
  apply Finset.sum_congr rfl;intro x _
  simp only [oldRoundtrip,Mode.baseline_entry,ordinary];rfl
include live pr sep in
theorem read0 (k:Fin B) (u:Tile 0) (b:Fin n) (apart:src s k u≠dst s k u):
    moment (A G reg σ F) (C G reg σ F O) s k u b=(CNF.momentNat G reg σ F O s k u b.val:ℚ):=by
  rw [←CNF.moment_acquired G reg σ F O s live rationalMap live pr sep k u b apart,
    Mode.native s live (Kernel.last a) (0:ℚ) F O k u b apart,moment]
  apply Finset.sum_congr rfl;intro x _;simp only [oldRoundtrip,ordinary];rfl
def target (k:Fin B) (u:Tile 0) (b:ℕ):ℚ:=
  ∑i:Fin (O.tiles.rows k (dst s k u)),weight O.tiles s live k u b i*MarkedRows.differentiated G reg σ F O s (dst s k u) k i
theorem sumSwap {X Y I:Type} [Fintype X] [Fintype Y] [Fintype I] (f:X→Y→I→ℚ):
    (∑x,∑y,∑i,f x y i)=∑i,∑x,∑y,f x y i:=
  (Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)).trans Finset.sum_comm
theorem targets (k:Fin B) (u:Tile 0) (b:Fin n):
    receiver (A G reg σ F) (C G reg σ F O) s live k u b=target G reg σ F O s live k u b.val:=by
  let g:=dst s k u;let w:=weight O.tiles s live k u b.val
  let j:=fun (x:ColBits O.tiles g) (y:RowBits O.tiles g) (i:Fin (O.tiles.rows k g))=>
    w i*(retainedCol F O g x*(retainedRow F O g y*MarkedRows.rowTerm G reg σ F O s g k i y x))
  calc
    _=∑x:ColBits O.tiles g,∑y:RowBits O.tiles g,∑i,j x y i:=by
      unfold receiver;rw [Fintype.sum_prod_type,Finset.sum_comm]
      apply Finset.sum_congr rfl;intro x _;apply Finset.sum_congr rfl;intro y _
      rw [oldRoundtrip,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro i _;dsimp only [j,w,g,old_,inherited,MarkedRows.rowTerm,ordinary,packetBits,C,CNF.inChart,sign,DerivativeVertex.increment];ring
    _=∑i,∑x,∑y,j x y i:=sumSwap j
    _=_:=by
      unfold target MarkedRows.differentiated
      apply Finset.sum_congr rfl;intro i _;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro x _
      rw [Finset.mul_sum,Finset.mul_sum]
include pr sep in
theorem positive_target (room:1<a) (k:Fin B) (u:Tile 0) (b:ℕ) (apart:src s k u≠dst s k u) (occupied:0<O.tiles.cols k (src s k u) u):
    0<target G reg σ F O s live k u b:=by
  obtain ⟨x⟩:=target_exists F O s pr k (src s k u) u ⟨0,occupied⟩
  have pos (i:Fin (O.tiles.rows k (dst s k u))):0<weight O.tiles s live k u b i*MarkedRows.differentiated G reg σ F O s (dst s k u) k i:=by
    have gap:=gap_sign O.tiles s room pr k (dst s k u) i u apart
    exact mul_pos_of_neg_of_neg (negative a b _ gap.1) (MarkedRows.signed G reg σ F O s live pr _ sep k i).2
  exact Finset.sum_pos' (fun i _=>(pos i).le) ⟨x,Finset.mem_univ x,pos x⟩
include pr sep in
theorem concrete (room:1<a) (k:Fin B) (u:Tile 0) (b:Fin n) (apart:src s k u≠dst s k u):
    (∏g,child (A G reg σ F) (C G reg σ F O) s live k u b ε g)=
    inr (target G reg σ F O s live k u b.val*((CNF.momentNat G reg σ F O s k u b.val:ℚ)*
      ∏g∈(Finset.univ.erase (dst s k u)).erase (src s k u),(CNF.baseNat G reg σ F O g:ℚ))):=by
  rw [joint _ _ s live room pr k u b apart,targets,read0 G reg σ F O s live pr sep k u b apart]
  simp_rw [base0 G reg σ F O s live pr sep]
end Paper7.FourCloneMoment.ProbeDerivative
#print axioms Paper7.FourCloneMoment.ProbeDerivative.concrete
#print axioms Paper7.FourCloneMoment.ProbeDerivative.positive_target

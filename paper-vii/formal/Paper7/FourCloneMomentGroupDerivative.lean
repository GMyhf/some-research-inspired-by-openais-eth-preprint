import Paper7.FourCloneMomentDualRows
import Paper7.FourCloneMomentOriginalWeights

/-! Differentiate the completed product over the actual child groups.
The single target has zero constant coefficient, so its derivative
is multiplied by the original zero-probe value of every other child. -/
noncomputable section
namespace Paper7.FourCloneMoment.ProbeDerivative
open FinitePrecision NativeCauchy TruncatedProbeMenu NativeNetwork NativePackets NativeTiles ModeLabels
  SelectedRows SelectedPacket NativePacketSum TrivSqZeroExt
open scoped BigOperators Classical DualNumber
theorem inr_times (a:ℚ) (m:D):(inr a:D)*m=inr (a*forget m):=by
  apply TrivSqZeroExt.ext
  · simp
  · change 0*m.snd+a*m.fst=a*m.fst;ring
theorem markedProduct {I:Type} [Fintype I] [DecidableEq I] (f:I→D) (i:I) (v:ℚ) (at_:f i=inr v):
    (∏j,f j)=inr (v*∏j∈Finset.univ.erase i,forget (f j)):=by
  rw [←Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),at_,inr_times,map_prod]
variable {a B r n:ℕ} {N:Net D} (F:Packing N a B) (O:Ownership F 0 r)
  (s:Symbols B r) (live:0<a) (room:1<a) (pr:Printed O.tiles s)
  (k:Fin B) (u:Tile 0) (b:Fin n) (apart:src s k u≠dst s k u)
abbrev old_ (g:Fin r) (x:Bits O.tiles g):=forget (inherited O.tiles (retainedRow F O) (retainedCol F O) g x)
abbrev ordinary (g:Fin r) (x:Bits O.tiles g) (p:Fin B):=Mode.rows O.tiles s (Kernel.last a) (0:ℚ) p g (packetBits O.tiles g x p)
def mass (g:Fin r):ℚ:=∑x:Bits O.tiles g,old_ F O g x*∏p,ordinary F O s g x p
def moment:ℚ:=let g:=src s k u
  ∑x:Bits O.tiles g,old_ F O g x*(∏p,ordinary F O s g x p)*measurement O.tiles k g u b.val (packetBits O.tiles g x k).2
def receiver:ℚ:=let g:=dst s k u
  ∑x:Bits O.tiles g,old_ F O g x*
    ((∑i:Fin (O.tiles.rows k g),(sign ((packetBits O.tiles g x k).1 i)*weight O.tiles s live k u b.val i)*
      ∏j∈Finset.univ.erase i,Mode.ordinaryLeg O.tiles s (Kernel.last a) (0:ℚ) k g (packetBits O.tiles g x k) j)*
     ∏p∈Finset.univ.erase k,ordinary F O s g x p)
abbrev child (z:D) (g:Fin r):=contraction (SelectedRecurrence.childNet s live (Kernel.last a) z F O (Mode.singleton s k u b) g)
theorem read_measure {P:Layout a B} (L:TileMap P 0 r) (k:Fin B) (g:Fin r) (x:PBits L k g):
    forget (measurement (R:=D) L k g u b.val x.2)=measurement (R:=ℚ) L k g u b.val x.2:=by
  simp only [measurement,map_sum,map_mul,map_pow,map_natCast,bitR,apply_ite forget,map_zero,map_one]
theorem quiet (g:Fin r) (ns:g≠src s k u) (nt:g≠dst s k u):
    forget (child F O s live k u b ε g)=mass F O s g:=by
  rw [child,SelectedRecurrence.child_value,value,map_sum];apply Finset.sum_congr rfl;intro x _
  rw [map_mul,map_prod];apply congrArg (_*·);apply Finset.prod_congr rfl;intro p _
  rw [Mode.plain O.tiles s live _ _ k u b p g _ (Or.inr nt) ns,rows_head]
theorem source (apart:src s k u≠dst s k u):
    forget (child F O s live k u b ε (src s k u))=moment F O s k u b:=by
  rw [child,Mode.native s live (Kernel.last a) (ε:D) F O k u b apart,map_sum]
  apply Finset.sum_congr rfl;intro x _
  rw [map_mul,map_mul,map_prod,read_measure]
  simp only [rows_head]
include room pr apart in
theorem target_child:
    child F O s live k u b ε (dst s k u)=inr (receiver F O s live k u b):=by
  let g:=dst s k u
  rw [child,SelectedRecurrence.child_value,value];change (∑x:Bits O.tiles g,_)=inr (∑x:Bits O.tiles g,_)
  rw [TrivSqZeroExt.inr_sum];apply Finset.sum_congr rfl;intro x _
  have marked:=markedProduct (fun p=>entry O.tiles s live (Kernel.last a) (ε:D) (Mode.singleton s k u b) p g (packetBits O.tiles g x p)) k _
    (target_value O.tiles s live k room pr u b apart (packetBits O.tiles g x k))
  rw [marked,mul_comm,inr_times]
  apply congrArg (TrivSqZeroExt.inr (R:=ℚ));rw [mul_comm];apply congrArg (_*·);apply congrArg (_*·)
  apply Finset.prod_congr rfl;intro p h
  change forget (entry O.tiles s live (Kernel.last a) (ε:D) (Mode.singleton s k u b) p g (packetBits O.tiles g x p))=_
  rw [Mode.plain O.tiles s live _ _ k u b p g _ (Or.inl (Finset.mem_erase.mp h).1) apart.symm,rows_head]
include room pr apart in
theorem joint:
    (∏g,child F O s live k u b ε g)=inr (receiver F O s live k u b*(moment F O s k u b*
      ∏g∈(Finset.univ.erase (dst s k u)).erase (src s k u),mass F O s g)):=by
  rw [markedProduct _ (dst s k u) _ (target_child F O s live room pr k u b apart)]
  apply congrArg (TrivSqZeroExt.inr (R:=ℚ));apply congrArg (_*·)
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨apart,Finset.mem_univ _⟩),source F O s live k u b apart]
  apply congrArg (_*·);exact Finset.prod_congr rfl (fun g h=>quiet F O s live k u b g (Finset.mem_erase.mp h).1 (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1)
end Paper7.FourCloneMoment.ProbeDerivative
#print axioms Paper7.FourCloneMoment.ProbeDerivative.joint

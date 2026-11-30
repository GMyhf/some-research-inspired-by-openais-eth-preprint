import Paper7.FourCloneMomentRoutedMarginal
import Paper7.FourCloneMomentClearedCoefficient

/-! The multiplicative conversion from a centered completed readout
to its unnormalized J7 source moment is one positive public integer.
Its computation uses only the graph with every input sign set to false. -/
noncomputable section
namespace Paper7.FourCloneMoment.ProbeDerivative
open FinitePrecision NativeNetwork NativePackets NativeTiles ModeLabels NativeCauchy MarkedRows
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3) (σ:V→Bool)
  {a B r:ℕ} (F:Packing (CNF.network G reg ℚ σ) a B) (O:Ownership F 0 r) (s:Symbols B r)
  (live:0<a) (room:1<a) (pr:Printed O.tiles s) (sep:Routing.separate F) (miss:∀v,¬Routing.last_ F (CNF.pinWire G v))
  (k:Fin B) (u:Tile 0) (apart:src s k u≠dst s k u)
def under (ρ:V→Bool):Packing (CNF.network G reg ℚ ρ) a B:=⟨F.P,F.M,F.rowWire,F.colWire,F.aligns⟩
def ownership (ρ:V→Bool):Ownership (under G reg σ F ρ) 0 r:=⟨O.tiles,O.rg,O.cg,O.row_in,O.col_in⟩
def gain (b:ℕ):ℕ:=(∑i,rowAmount G reg σ F O s live k u b i)*
  ∏g∈(Finset.univ.erase (dst s k u)).erase (src s k u),CNF.baseNat G reg σ F O g
include room pr sep apart in
theorem gain_pos (b:ℕ) (occ:0<O.tiles.cols k (src s k u) u):0<gain G reg σ F O s live k u b:=by
  obtain ⟨i⟩:=target_exists F O s pr k (src s k u) u ⟨0,occ⟩
  have dk:=ClearedSize.clears (gapNat O.tiles s live k u) b i
  have nonzero:0<U O.tiles s live k u b:=by unfold U denominator ClearedSize.oddDenominator;apply Finset.prod_pos;intro q _;exact pow_pos (gap_real O.tiles s live room pr k u apart q).2.1 _
  let dd:=Drow O.tiles s live k u i
  have den:0<dd^(b+1):=pow_pos (gap_real O.tiles s live room pr k u apart i).2.1 _
  have q:0<U O.tiles s live k u b/dd^(b+1):=Nat.div_pos (Nat.le_of_dvd nonzero dk) den
  have val:0<MarkedRows.magnitude (Trow G reg σ F O s k u i):=(magnitude_real G reg σ F O s live pr _ sep k i).2.1
  have cpos:0<(Kernel.binomial a).natAbs:=Int.natAbs_pos.mpr (Kernel.binomial_sign a).ne
  have term:0<rowAmount G reg σ F O s live k u b i:=by
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos q cpos) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)) val
  exact Nat.mul_pos (term.trans_le (Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)))
    (Finset.prod_pos (fun j _=>CNF.base_positive G reg σ F O j))
include live pr sep miss in
theorem sameTarget (ρ:V→Bool) (g:Fin r) (p:Fin B) (i:Fin (O.tiles.rows p g)):
    differentiated G reg σ F O s g p i=
    differentiated G reg ρ (under G reg σ F ρ) (ownership G reg σ F O ρ) s g p i:=by
  rw [public_value G reg σ F O g miss s live pr sep p i,public_value G reg ρ (under G reg σ F ρ) (ownership G reg σ F O ρ) g miss s live pr sep p i]
  rfl
include pr sep miss in
theorem public_gain (ρ:V→Bool) (b:ℕ):gain G reg σ F O s live k u b=
    gain G reg ρ (under G reg σ F ρ) (ownership G reg σ F O ρ) s live k u b:=by
  unfold gain;apply congrArg₂ (·*·)
  · apply Finset.sum_congr rfl;intro i _
    unfold rowAmount Trow;rw [sameTarget G reg σ F O s live pr sep miss ρ]
    rfl
  · apply Finset.prod_congr rfl;intro j _
    rw [CNF.graph_base G reg σ F O j miss,CNF.graph_base G reg ρ (under G reg σ F ρ) (ownership G reg σ F O ρ) j miss]
    rfl
theorem entire (b:ℕ):cleared G reg σ F O s live k u b=gain G reg σ F O s live k u b*CNF.momentNat G reg σ F O s k u b:=by
  unfold cleared gain;ring
include room pr sep miss apart in
theorem divide (b:ℕ) (occ:0<O.tiles.cols k (src s k u) u):
    let ρ:=fun _:V=>false
    cleared G reg σ F O s live k u b/gain G reg ρ (under G reg σ F ρ) (ownership G reg σ F O ρ) s live k u b=
    CNF.momentNat G reg σ F O s k u b:=by
  dsimp only;rw [←public_gain G reg σ F O s live pr sep miss k u (fun _=>false),entire, Nat.mul_div_cancel_left _ (gain_pos G reg σ F O s live room pr sep k u apart b occ)]
end Paper7.FourCloneMoment.ProbeDerivative
#print axioms Paper7.FourCloneMoment.ProbeDerivative.public_gain
#print axioms Paper7.FourCloneMoment.ProbeDerivative.divide
